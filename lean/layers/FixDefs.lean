import Layers

namespace Whole.Grid.Fixed
def S : ℤ := 2^896

structure Box where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

def Box.Ok (a : Box) (x : ℝ) : Prop :=
  (a.lo:ℝ) ≤ S*x ∧ (S:ℝ)*x ≤ a.hi

def int (k : ℤ) : Box := ⟨S*k,S*k⟩
def nat (n : ℕ) := int (n:ℤ)
def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Box.neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def Box.sub (a b : Box) := a.add b.neg
def Box.smul (a : Box) (n : ℕ) : Box := ⟨a.lo*n,a.hi*n⟩
def Box.divN (a : Box) (n : ℕ) : Box := ⟨a.lo/n,-((-a.hi)/n)⟩
def Box.mul (a b : Box) : Box :=
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let u := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  ⟨l/S,-((-u)/S)⟩
def Box.clip (a : Box) : Box := ⟨max 0 a.lo,max 0 a.hi⟩
def Box.mulNN (a b : Box) : Box := ⟨max 0 a.lo * max 0 b.lo / S,-((-(a.hi*b.hi))/S)⟩
def Box.divNN (a b : Box) : Box := ⟨max 0 a.lo * S / b.hi,-((-(a.hi*S))/b.lo)⟩
def Box.powNN (a : Box) : ℕ → Box
  | 0 => nat 1
  | n+1 => (a.powNN n).mulNN a
def Box.scale (a : Box) (k : ℤ) : Box :=
  if k < 0 then ⟨a.hi*k,a.lo*k⟩ else ⟨a.lo*k,a.hi*k⟩

end Whole.Grid.Fixed
