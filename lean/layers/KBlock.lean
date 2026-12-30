import KLogCert
namespace Whole.Grid.K

def cent (vs : List Nat) (k j : Nat) :=
  Nat.mod (Nat.shiftRight (vs[k]?.getD 0) (Nat.mul 184 j)) (Nat.pow 2 184)
def rad := Nat.pow 2 722
def ticks := Nat.pow 2 720
def target (vs : List Nat) (k j : Nat) :=
  let c := Nat.mul ticks (cent vs k j)
  I.mk (Nat.sub c rad) (Nat.add c rad)
def cm (k : Nat) := bif Nat.ble k 17 then 3 else bif Nat.ble k 19 then 5 else 7
def ht (k : Nat) :=
  ([165,234,165,234,153,222,141,210,129,198,117,186,107,176,97,166,73,142,255,360,310,465] : List Nat)[k]?.getD 0
def seq (n w k j : Nat) : I :=
  let t := node n
  let l := proxy w
  let r := prime t
  bif Nat.ble k 17 then rank 3 l r j else
    bif Nat.ble k 19 then rank 5 l r j else rank 7 l r j
def contrib (n w k j : Nat) := (weight (node n) (ht k)).mul (seq n w k j)
def subTotal (n : Nat) (ws : List Nat) (k j : Nat) : I :=
  match ws with
  | [] => ⟨0,0⟩
  | v::vs => (contrib n v k j).add (subTotal (Nat.succ n) vs k j)
def checkTab (b : Nat → Nat → Bool) : Bool :=
  Z.all (fun k => Z.all (b k) 129) 22
def block (n : Nat) (ws vs : List Nat) : Bool :=
  checkTab fun k j => inside (target vs k j) (subTotal n ws k j)
end Whole.Grid.K
