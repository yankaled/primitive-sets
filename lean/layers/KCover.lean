import KBlock

namespace Whole.Grid.K

abbrev Tables := List (List Nat)

def cells (vs : Tables) (k j : Nat) : Nat :=
  vs.foldr (fun v s => Nat.add (cent v k j) s) 0

def merge (vs : Tables) (v : List Nat) : Bool :=
  checkTab fun k j => Nat.beq (cells vs k j) (cent v k j)

/-- The primitive checks use just the Lean kernel and Init.
The indices force all intermediate nodes to occur exactly once. -/
inductive LogRows : Nat → List Nat → Prop where
  | nil {n} : LogRows n []
  | cons {n w ws} (head : logCheck n w = true) (tail : LogRows (Nat.succ n) ws) :
    LogRows n (w::ws)

inductive Covers : Nat → Nat → Tables → Prop where
  | empty {n} : Covers n n []
  | push {n b : Nat} {ws v : List Nat} {vs : Tables}
      (logsOk : LogRows n ws) (checked : block n ws v = true) (pos : 0 < ws.length)
      (rest : Covers (n+ws.length) b vs) :
      Covers n b (v::vs)
  | join {a b c : Nat} {us vs : Tables} (left : Covers a b us) (right : Covers b c vs) :
      Covers a c (us ++ vs)
  | reduce {a b : Nat} {vs : Tables} {v : List Nat}
      (rows : Covers a b vs) (checked : merge vs v = true) : Covers a b [v]

end Whole.Grid.K
