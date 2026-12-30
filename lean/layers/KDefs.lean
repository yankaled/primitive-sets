import Init

namespace Whole.Grid.K
def S : Nat := Nat.pow 2 896
structure I where
  lo : Nat
  hi : Nat
deriving Repr
def unit : I := ⟨S,S⟩
def up (a b : Nat) := Nat.div (Nat.add a (Nat.sub b 1)) b
def I.mul (a b : I) : I := ⟨Nat.div (Nat.mul a.lo b.lo) S, up (Nat.mul a.hi b.hi) S⟩
def I.add (a b : I) : I := ⟨Nat.add a.lo b.lo, Nat.add a.hi b.hi⟩
def I.smul (a : I) (n : Nat) : I := ⟨Nat.mul a.lo n, Nat.mul a.hi n⟩
def I.div (a : I) (n : Nat) : I := ⟨Nat.div a.lo n, up a.hi n⟩
def I.pow (a : I) (k : Nat) : I := Nat.rec (motive := fun _ => I) unit (fun _ v => v.mul a) k
end Whole.Grid.K
