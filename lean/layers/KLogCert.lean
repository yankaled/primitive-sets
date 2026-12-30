import KNodes
namespace Whole.Grid.K

-- One digit stores the centre of log zeta, with scale 2^192.
def digit (w k : Nat) := Nat.mod (Nat.shiftRight w (Nat.mul 200 (Nat.sub k 1))) (Nat.pow 2 200)
def proxy (w k : Nat) : I :=
  let x := Nat.add S (Nat.mul (digit w k) (Nat.pow 2 704))
  ⟨Nat.sub x (Nat.pow 2 707),Nat.add x (Nat.pow 2 707)⟩
def inside (x y : I) := Nat.ble x.lo y.lo && Nat.ble y.hi x.hi
def logCheck (n w : Nat) : Bool :=
  let t := node n
  logValid n t && Z.all (fun j =>
    let k := Nat.add j 1
    inside (proxy w k) (logs n t k)) 224

end Whole.Grid.K
