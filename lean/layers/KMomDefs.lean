import KExp

/-! All 129 prefix moments share two elementary enclosures. Horner
evaluation starts at the most negative node. No powers of the step
ratio are recomputed. -/
namespace Whole.Grid.K
namespace Moments

def ratio := negExp (unit.div 14)
def base := negExp (unit.smul 120)
def part (k n : Nat) : I := Nat.rec (motive := fun _ => I) ⟨0,0⟩
  (fun i a => (a.mul ratio).add (unit.smul (Nat.pow (Nat.sub 4200 i) k))) n

def fact (n : Nat) := Nat.rec (motive := fun _ => Nat) 1
  (fun i a => Nat.mul (Nat.succ i) a) n

def raw (k : Nat) : I :=
  ((part k 4201).mul base).div (Nat.mul (Nat.pow 14 (Nat.succ k)) (fact k))

def check (k : Nat) (b : I) : Bool :=
  Nat.beq (raw k).lo b.lo && Nat.beq (raw k).hi b.hi &&
  Nat.ble b.hi (Nat.add b.lo (Nat.pow 2 476))

end Moments
end Whole.Grid.K
