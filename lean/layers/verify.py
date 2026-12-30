#!/usr/bin/env python3
"""Rebuild all local Lean modules from source and audit the exported proofs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = '8a178386ffc0f5fef0b77738bb5449d50efeea95'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
REPORTS = {'Audit': 63, 'DependencyReport': 22, 'ExtensionAudit': 13, 'OrdinaryAudit': 7}
PARTS = range(147)


def source(name):
    return (ROOT / (name + '.lean')).read_text(encoding='utf-8')


def imports(name):
    return re.findall(r'^import (\S+)', source(name), re.M)


def external(name):
    return name == 'Init' or name.startswith('Mathlib.')


def modules(certificates_only=False):
    order = []
    def include(name):
        if name in order:
            return
        for dep in imports(name):
            if not external(dep):
                include(dep)
            elif certificates_only and dep != 'Init':
                raise SystemExit(f'{name} needs {dep}')
        order.append(name)
    include('KHeads')
    include('KCertificate')
    if not certificates_only:
        include('Audit')
        include('DependencyReport')
        include('ExtensionAudit')
        include('OrdinaryAudit')
        if {p.stem for p in ROOT.glob('*.lean')} != set(order):
            raise SystemExit('Missing or unreferenced Lean modules.')
    return order


def scan(name):
    data = source(name)
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|ofReduceBool|trustCompiler)\b', data):
        raise SystemExit('Unexpected declaration or tactic in ' + name)
    if re.fullmatch(r'K[ZB]Part\d{3}', name):
        expected = 12 if name[1] == 'Z' else 4
        if data.count('by decide +kernel') != expected:
            raise SystemExit('Incomplete certificate file ' + name)


def audit(name, text):
    expected = set(re.findall(r'^#print axioms ([\w.]+)$', source(name), re.M))
    found = set(re.findall(r"'([\w.]+)' does not depend on any axioms", text))
    for decl, parts in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", text):
        used = {word.strip() for word in parts.split(',') if word.strip()}
        if not used <= STANDARD:
            raise SystemExit(f'Unexpected dependencies of {decl} {used - STANDARD}')
        found.add(decl)
    if len(expected) != REPORTS[name] or found != expected:
        raise SystemExit('Incomplete audit ' + str(expected ^ found))
    return f'PASS {len(found)} dependency checks in {name}'


def run(cmd, env, cwd):
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        raise SystemExit(p.stdout + '\nFailed command ' + str(cmd))
    return p.stdout


def check_hashes():
    for line in (ROOT / 'SHA256SUMS').read_text().splitlines():
        sha, file = line.split('  ', 1)
        if hashlib.sha256((ROOT / file).read_bytes()).hexdigest() != sha:
            raise SystemExit('Checksum mismatch for ' + file)
    print('PASS SHA256SUMS', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--certificates-only', action='store_true',
                    help='check prefix, node and sum certificates with Lean and Init only')
    ap.add_argument('--jobs', type=int, default=2,
                    help='concurrent numerical batches, default 2')
    ap.add_argument('--env', action='store_true', help='use LEAN_PATH for prebuilt pinned dependencies')
    ap.add_argument('--replay', action='store_true',
                    help='also run leanchecker after compilation, repeating the arithmetic')
    ap.add_argument('--modified', action='store_true',
                    help='allow editing the proofs by skipping release checksums')
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error('--jobs must be positive')
    if not args.modified:
        check_hashes()
    order = modules(args.certificates_only)
    for m in order:
        scan(m)
    base = dict(os.environ, LEAN_NUM_THREADS='1')
    paths = ''
    if not args.certificates_only:
        lock = json.loads((ROOT / 'lake-manifest.json').read_text())
        if next(p['rev'] for p in lock['packages'] if p['name'] == 'mathlib') != PIN:
            raise SystemExit('Unexpected mathlib revision.')
        print('Pinned mathlib', PIN, flush=True)
        paths = (base['LEAN_PATH'] if args.env else
                 run(['lake','env','printenv','LEAN_PATH'],base,ROOT).strip().splitlines()[-1])
        paths = os.pathsep.join(str((ROOT/p).resolve()) for p in paths.split(os.pathsep) if p)
    with tempfile.TemporaryDirectory(prefix='whole-layers-') as directory:
        tmp = Path(directory)
        env = dict(base, LEAN_PATH=directory + (os.pathsep + paths if paths else ''))
        (tmp / 'lean-toolchain').write_bytes((ROOT / 'lean-toolchain').read_bytes())
        version = run(['lean','--version'], env, tmp).strip()
        if 'version 4.29.0,' not in version:
            raise SystemExit('Expected Lean 4.29.0. Found ' + version)
        print(version, flush=True)

        def build(m):
            filename = m + '.lean'
            data = (ROOT / filename).read_bytes()
            (tmp / filename).write_bytes(data)
            flags = ['-DElab.async=false'] if re.match(r'K[ZB]Part|KAgg|KPack', m) else []
            text = run(['lean','-s','65536','-DwarningAsError=true',*flags,
                        '-o',m+'.olean',filename], env, tmp)
            if m in REPORTS:
                print(text, flush=True)
                print(audit(m, text), flush=True)
            print('PASS', m, hashlib.sha256(data).hexdigest(), flush=True)

        def batch(i):
            build(f'KZPart{i:03}')
            build(f'KBPart{i:03}')

        # Build all common imports once. The independent arithmetic batches
        # import only KLogCert or KBlock and their own zeta certificates.
        parallel = {f'K{part}Part{i:03}' for i in PARTS for part in ('Z', 'B')}
        before = []
        def prerequisites(m):
            if m in before:
                return
            for dep in imports(m):
                if not external(dep):
                    prerequisites(dep)
            before.append(m)
        for m in ('KBlock', 'KHeads', 'KGridVals'):
            prerequisites(m)
        for m in before:
            build(m)
        print('Checking 147 numerical batches. Each batch covers 12 nodes.', flush=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(batch, PARTS))
        for m in order:
            if m not in before and m not in parallel:
                build(m)
        if args.replay:
            simple = set(modules(True))
            init_env = dict(env, LEAN_PATH=directory)
            for m in order:
                if m in REPORTS:
                    continue
                text = run(['leanchecker','-v',m], init_env if m in simple else env, tmp)
                if 'replaying '+m not in text.splitlines():
                    raise SystemExit('Missing replay of '+m)
                print('REPLAY PASS', m, flush=True)
    if args.certificates_only:
        print('PASS prefix, node and sum certificates. Run the full check for the grid comparisons and the mathematical proofs.')
    else:
        print('PASS complete kernel verification. Only standard axioms were found.')


if __name__ == '__main__':
    main()
