import FixDefs

/-! Fixed-point Möbius inversion, prime deletion, clipping and rank recurrence.
Index 0 is included in each input array. For ranks, q[0] is the power at
frequency one. The rank recurrence delays division until after summation. -/
namespace Whole.Grid.Fixed

def muTable : Array ℤ :=
  #[0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, 1, 1, 1, 0, -1, 0, 1, 0, 1, 1, 1, 0, -1, 0, 0, 0, -1, -1, -1, 0, -1, 1, -1, 0, -1, -1, 1, 0, -1, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, 1, 1, 0, 0, -1, 0, -1, 0, 0, -1, 1, 0, -1, 1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 0, 0, -1, 0, 0, -1, -1, 0, 0, 1, 1, -1, 0, -1, -1, 1, 0, 1, -1, 1, 0, 0, -1, -1, 0, -1, 1, -1, 0, -1, 0, -1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, -1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, -1, -1, 0]

def muRank (n : ℕ) : ℤ := muTable[n]?.getD 0
def rankGet (a : Array Box) (n : ℕ) : Box := a[n]?.getD (nat 0)

def rankSum (f : ℕ → Box) : ℕ → Box
  | 0 => nat 0
  | n+1 => (rankSum f n).add (f n)

def rankMob (l : Array Box) (k : ℕ) : Box :=
  rankSum (fun a =>
    let j := a+1
    let u := muRank j
    if u = 0 then nat 0 else ((rankGet l (j*k)).scale u).divN j)
    (224/k)

def rankRadius : Box :=
  let v := (nat 3).divN (2^224)
  ⟨-v.hi, v.hi⟩

def rankBuild (start : Box) (step : Array Box → ℕ → Box) : ℕ → Array Box
  | 0 => #[start]
  | n+1 =>
    let a := rankBuild start step n
    a.push (step a n)

def rankPrime (b : Box) : Array Box :=
  rankBuild (nat 1) (fun a n => (rankGet a n).mulNN b) 128

def rankDelete (m k : ℕ) (a b c : Array Box) : Box :=
  let x := rankGet a k
  let y := if 3 < m then x.add (rankGet b k) else x
  if 5 < m then y.add (rankGet c k) else y

def rankPowers (m : ℕ) (l r : Array Box) : Array Box :=
  let a := rankPrime (rankGet r 2)
  let b := if 3 < m then rankPrime (rankGet r 3) else #[]
  let c := if 5 < m then rankPrime (rankGet r 5) else #[]
  Array.ofFn fun j : Fin 128 =>
    let k := j.val+1
    (((rankMob l k).sub (rankDelete m k a b c)).add rankRadius).clip

def rankProduct (a b : Box) : Box :=
  ⟨max 0 a.lo * max 0 b.lo, a.hi * b.hi⟩

def rankStep (q a : Array Box) (n : ℕ) : Box :=
  (rankSum (fun k => rankProduct (rankGet q k) (rankGet a (n-k))) (n+1)).divN
    (S.toNat * (n+1))

def rankSeries (q : Array Box) : Array Box := rankBuild (nat 1) (rankStep q) 128

def ranks (m : ℕ) (l r : Array Box) : Array Box := rankSeries (rankPowers m l r)

end Whole.Grid.Fixed
