import FixTransDefs

/-! Integer evaluation of the two Euler-transform endpoints used in the
grid comparisons. The only failed checks are a nonpositive denominator
bound or a nonpositive argument bound for a logarithm. -/
namespace Whole.Grid.Fixed
namespace Zeta

def lookup (a : Array Box) (k : ℕ) := a[k]?.getD (nat 0)
def inflate (a : Box) (e : ℤ) : Box := ⟨a.lo-e, a.hi+e⟩

/-- A dropped power is at most 2^(-240). The Euler numerator has
absolute value at most 2^400. The allowance here is before division. -/
def tiny : ℤ := 2^656
def allowance : ℤ := tiny * 2^400

def binoms : Array ℤ := Array.ofFn fun k : Fin 400 => (Nat.fast_choose 400 k.val:ℤ)
def zPrefix : ℕ → ℤ
  | 0 => 0
  | n+1 => zPrefix n + binoms[n]?.getD 0
def coefficients : Array ℤ :=
  Array.ofFn fun k : Fin 400 => (-1:ℤ)^k.val * (2^400 - zPrefix (k.val+1))
def factors : Array Box :=
  Array.ofFn fun k : Fin 400 => logBox (nat (k.val+1))
def root (v : Box) (r : ℕ) := expNeg ((lookup factors r).mulNN v)

/-- Add one signed power series to the accumulator. Once a power falls
below the threshold, all subsequent powers are covered by allowance. -/
def scatter (a : Box) (c : ℤ) (k : ℕ) (p : Box) (l : Array Box) : ℕ → Array Box
  | 0 => l
  | f+1 =>
    if p.hi ≤ tiny then l else
      let v := (lookup l k).add (p.scale c)
      scatter a c (k+1) (p.mulNN a) (l.setIfInBounds k v) f

def totals (v : Box) : ℕ → Array Box
  | 0 => Array.replicate 225 (nat 0)
  | r+1 =>
    let a := root v r
    scatter a (coefficients[r]?.getD 0) 1 a (totals v r) 224

def cover (a : Box) : Box := ⟨0,a.hi⟩
def poleError := expNeg (nat 120)
def extra (pole : Bool) (k : ℕ) : Box := if pole then poleError.smul (3*k) else nat 0

def finish (a p r : Box) : Option Box :=
  let den := (nat 1).sub (p.smul 2)
  if 0 < den.lo then
    let numer := ((inflate a (400*allowance)).divN (2^400)).add (cover ((nat 1).divN (2^400)))
    let q := numer.divNN den
    if 0 < q.lo then
      let z := logBox q
      some (inflate z (z.hi-z.lo+r.hi))
    else none
  else none

def entry (pole : Bool) (a : Array Box) (k : ℕ) (p : Box) : Option Box :=
  if pole ∧ k = 1 then some (nat 0) else finish (lookup a k) p (extra pole k)

def pack (pole : Bool) (a : Array Box) (y : Box) (k : ℕ) (p : Box)
    (l : Array Box) : ℕ → Option (Array Box)
  | 0 => some l
  | f+1 =>
    (entry pole a k p).bind fun v =>
      pack pole a y (k+1) (p.mulNN y) (l.setIfInBounds k v) f

def table (v : Box) (pole : Bool) : Option (Array Box) :=
  let y := root v 1
  pack pole (totals v 400) y 1 y (Array.replicate 225 (nat 0)) 224

/-- Shared by all i ≤ -1680. Only the k = 1 cell depends on i. -/
def cached : Option (Array Box) := table (nat 1) true

end Zeta

def logs (i : ℤ) (t : Box) : Option (Array Box) :=
  if i ≤ -1680 then
    Zeta.cached.map fun a =>
      a.setIfInBounds 1 (Zeta.inflate ((int i).divN 14).neg t.hi)
  else Zeta.table ((nat 1).add t) false

end Whole.Grid.Fixed
