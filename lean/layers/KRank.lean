import KDefs

/-! Natural-number grid evaluator. The Möbius function is stored in base four.
Each log box includes a shift of one. The two nonnegative sums below cancel
that shift before clipping. The rank recurrence rounds once per coefficient. -/
namespace Whole.Grid.K

def rankMu (d : Nat) := Nat.mod (Nat.div
  466566338957599243345024595346110706138003731206217713220639368770254257972560381183643466640985097766480969343812460851543686194960548
  (Nat.pow 4 d)) 4

def rankTerm (l : Nat → I) (k sign d : Nat) : I :=
  let j := rankMu d
  if Nat.beq j 0 then ⟨0,0⟩
  else (if Nat.beq j sign then l (Nat.mul d k) else unit).div d

def rankMob (l : Nat → I) (k sign : Nat) : I :=
  Nat.rec (motive := fun _ => I) ⟨0,0⟩
    (fun j z => z.add (rankTerm l k sign (Nat.succ j))) (Nat.div 224 k)

def rankExc (m : Nat) (r : Nat → I) (k : Nat) : I :=
  let a := (r 2).pow k
  let b := if Nat.beq m 3 then a else a.add ((r 3).pow k)
  if Nat.beq m 7 then b.add ((r 5).pow k) else b

def rankRad : Nat := Nat.mul 3 (Nat.pow 2 672)

def rankClip (a b : I) : I :=
  ⟨Nat.sub a.lo (Nat.add b.hi rankRad),Nat.sub (Nat.add a.hi rankRad) b.lo⟩

def rankQ (m : Nat) (l r : Nat → I) (k : Nat) : I :=
  rankClip (rankMob l k 1) ((rankMob l k 2).add (rankExc m r k))

/-- At (n,k) this gives the numerator of a shifted rank recurrence,
using powers with indices k through k+n. At k=1 it produces rank n+1
after division by the fixed scale and n+1. -/
def rankCorr (round : Nat → Nat → Nat) (q : Nat → Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun k => Nat.mul S (q k))
    (fun j prev k => Nat.add
      (Nat.mul (round (prev 1) (Nat.mul S (Nat.succ j))) (q k))
      (prev (Nat.succ k))) n

def rankSeq (round : Nat → Nat → Nat) (q : Nat → Nat) (n : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) n S
    (fun j => round (rankCorr round q j 1) (Nat.mul S (Nat.succ j)))

def rank (m : Nat) (l r : Nat → I) (j : Nat) : I :=
  let q := rankQ m l r
  ⟨rankSeq Nat.div (fun k => (q k).lo) j,
   rankSeq up (fun k => (q k).hi) j⟩

end Whole.Grid.K
