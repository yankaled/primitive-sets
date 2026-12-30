import KRank

/-! A common box for each rank and cutoff on the entire pole range.
The node-dependent first coefficient has a known linear shift. Its
exponential contributes the separately enclosed moment sequence. -/
namespace Whole.Grid.K

def prefixFactor (t : I) : I := ⟨Nat.sub S (Nat.mul 5 t.hi), S⟩
def prefixPrime (t : I) (p : Nat) : I := (prefixFactor t).div p

def prefixValid (m : Nat) (l : Nat → I) (t : I) : Bool :=
  Nat.ble 1 (rankQ m l (prefixPrime t) 1).lo

def prefixSum (f : Nat → I) (n : Nat) : I :=
  Nat.rec (motive := fun _ => I) ⟨0,0⟩ (fun j v => v.add (f j)) n

def prefixRank (m : Nat) (l : Nat → I) (t : I) (mom : Nat → I) (j : Nat) : I :=
  prefixSum (fun k => (mom k).mul
    ((prefixFactor t).mul (rank m l (prefixPrime t) (Nat.sub j k)))) (Nat.succ j)

end Whole.Grid.K
