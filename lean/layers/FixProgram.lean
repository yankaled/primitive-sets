import FixRankDefs
import FixZetaDefs
import GridData

namespace Whole.Grid.Fixed

def ordinates : Array ℕ :=
  #[165,234,165,234,153,222,141,210,129,198,117,186,107,176,97,166,73,142,255,360,310,465]

def height (k : ℕ) := ordinates[k]?.getD 0
def cutoff (k : ℕ) := if k < 18 then 3 else if k < 20 then 5 else 7

def tBox (i : ℤ) : Option Box :=
  if i ≤ 0 then some (expNeg ((int (-i)).divN 14))
  else
    let b := expNeg ((int i).divN 14)
    if 0 < b.lo then some ((nat 1).divNN b) else none

def weightBox (t : Box) (k : ℕ) :=
  (t.divN 14).mulNN (expNeg ((t.smul (height k)).divN 100))

def primeLogs := Array.ofFn fun p : Fin 7 =>
  if p.val = 0 then nat 0 else logBox (nat p.val)

def primeArray (t : Box) := Array.ofFn fun p : Fin 7 =>
  expNeg ((rankGet primeLogs p.val).mulNN ((nat 1).add t))

def tabulate (f : ℕ → Box) := Array.ofFn fun k : Fin 2838 => f k.val
def flat (k j : ℕ) := 129*k+j
def plus (a b : Array Box) :=
  tabulate fun n => (rankGet a n).add (rankGet b n)
def zeroTable := tabulate fun _ => nat 0

def averages (t : Box) (l : Array Box) : Array Box :=
  let r := primeArray t
  let a := ranks 3 l r
  let b := ranks 5 l r
  let c := ranks 7 l r
  let w := Array.ofFn fun k : Fin 22 => weightBox t k.val
  tabulate fun n =>
    let k := n/129
    let v := if k < 18 then a else if k < 20 then b else c
    (rankGet w k).mulNN (rankGet v (n%129))

def step (i : ℤ) : Option (Array Box) :=
  (tBox i).bind fun t => (logs i t).map (averages t)

def totals (a : ℤ) : ℕ → Option (Array Box)
  | 0 => some zeroTable
  | n+1 => (totals a n).bind fun v => (step (a+n)).map (plus v)

def fits (v : Array Box) (k j : ℕ) : Bool :=
  let b := rankGet v (flat k j)
  let c := (center k j:ℤ)
  decide ((c-1)*S ≤ b.lo*scale ∧ b.hi*scale ≤ (c+1)*S)

def test (v : Array Box) : Bool :=
  (List.range 22).all fun k => (List.range 129).all fun j => fits v k j

def verify : Bool := (totals (-5880) 5965).any test

end Whole.Grid.Fixed
