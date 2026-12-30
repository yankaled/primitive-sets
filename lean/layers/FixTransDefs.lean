import FixDefs

/-! Integer-only evaluation of the exponential and logarithm. -/
namespace Whole.Grid.Fixed

def horner (u : Box) (k : ℕ) : ℕ → Box
  | 0 => nat 1
  | n+1 => (nat 1).sub ((u.mulNN (horner u (k+1) n)).divN (k+1))

def squares (a : Box) : ℕ → Box
  | 0 => a
  | n+1 =>
    let b := squares a n
    b.mulNN b

def expNeg (a : Box) : Box :=
  if 896*S ≤ a.lo then ⟨0,1⟩ else
  if a.hi ≤ 4096*S then
    let b := horner (a.divN (2^28)) 0 55
    squares ⟨b.lo-2,b.hi+2⟩ 28
  else ⟨0,S⟩

def logSeries (v p : Box) (k : ℕ) : ℕ → Box
  | 0 => ⟨0,4*p.hi⟩
  | n+1 =>
    if p.hi ≤ 2^384 then ⟨0,4*p.hi⟩ else
      ((p.smul 2).divN (2*k+1)).add (logSeries v (p.mulNN v) (k+1) n)

def logUnit (a : Box) : Box :=
  let z := (a.sub (nat 1)).divNN (a.add (nat 1))
  logSeries (z.mulNN z) z 0 256

def logTwo := logUnit (nat 2)

def logRaw (a : Box) : Box :=
  let b := (nat 1).sub ((nat 1).divNN a)
  ⟨b.lo,(a.sub (nat 1)).hi⟩

def logNorm (b : Box) : Box :=
  if S ≤ b.lo ∧ b.hi ≤ 3*S then logUnit b else logRaw b

def logBox (a : Box) : Box :=
  let i := a.lo.toNat.log2
  if i < 896 then
    let k := 896-i
    (logNorm (a.smul (2^k))).sub (logTwo.smul k)
  else
    let k := i-896
    (logNorm (a.divN (2^k))).add (logTwo.smul k)

end Whole.Grid.Fixed
