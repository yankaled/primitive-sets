import KRank
import KZeta
namespace Whole.Grid.K

def inv (a : I) : I := ⟨Nat.div (Nat.mul S S) a.hi, up (Nat.mul S S) a.lo⟩
def forward (n : Nat) := negExp ((unit.smul (Nat.sub n 5880)).div 14)
def node (n : Nat) : I :=
  bif Nat.ble n 5880 then negExp ((unit.smul (Nat.sub 5880 n)).div 14)
  else inv (forward n)
def weight (t : I) (h : Nat) : I := (t.div 14).mul (negExp ((t.smul h).div 100))
def prime (t : I) (p : Nat) : I :=
  let a := logOne (unit.smul p)
  negExp ((I.mk (Nat.sub a.lo S) (Nat.sub a.hi S)).mul (unit.add t))
def row (n m j : Nat) : I :=
  let t := node n
  rank m (logs n t) (prime t) j
def valid (n : Nat) : Bool :=
  (Nat.ble n 5880 || Nat.ble 1 (forward n).lo) && logValid n (node n)
end Whole.Grid.K
