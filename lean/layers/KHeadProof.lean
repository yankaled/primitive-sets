import KHeads
import KMomProof
import KPrefixProof
import KBlockProof
import KGridVals

noncomputable section
namespace Whole.Grid.K

set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

def lows (m : ℕ) := if m = 3 then lo3 else if m = 5 then lo5 else lo7
def highs (m : ℕ) := if m = 3 then hi3 else if m = 5 then hi5 else hi7
def initialBox (m j : ℕ) : I := ⟨(lows m)[j]?.getD 0, (highs m)[j]?.getD 0⟩

lemma prefix_checked {m : ℕ} (h : Small.Cutoff m) : prefixCheck m (lows m) (highs m) = true := by
  rcases h with rfl | rfl | rfl
  · exact pre3
  · exact pre5
  · exact pre7

lemma tEnd_ok : tEnd.Ok (time (-1680)) := node_ok (n:=4200) (by decide)

lemma edge_ok (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 224) :
    (edge k).LogOK (base (-1680) k - spread (-1680) k) ∧
    (edge k).LogOK (base (-1680) k + spread (-1680) k) := by
  have h := pole_cert
  rw [poleCheck,Bool.and_eq_true] at h
  have hf := Z.all_true h.2 (k-1) (by omega)
  rw [show Nat.add (k-1) 1 = k by change k-1+1=k; omega] at hf
  have hh := logs_ok (n:=4200) (t:=tEnd) tEnd_ok h.1 k hl hu
  exact ⟨inside_ok hf hh.1,inside_ok hf hh.2⟩

lemma initial_ok {k j : ℕ} {p : PP} (hp : Side p) (hk : k < 22) (hj : j ≤ 128) :
    (initialBox (cm k) j).Ok (acc p k j 4201) := by
  obtain ⟨hm,hh,h1,h2⟩ := lookup hk
  have hm' : Small.Cutoff (cm k) := hm.symm ▸ Fixed.cutoff_ok k
  have e := prefix_checked hm'
  rw [prefixCheck,Bool.and_eq_true] at e
  have hc : inside (initialBox (cm k) j) (prefixRank (cm k) edge tEnd mom j) = true :=
    Z.all_true e.2 j (by omega)
  have ho := prefix_ok hm' edge_ok tEnd_ok mom_ok e.1
    (show 0 ≤ (ht k:ℝ)/100 by linarith only [h1]) (by linarith only [h2]) j hj
  unfold acc Fixed.point
  rw [←hh,←hm]
  rcases hp with rfl|rfl
  · exact inside_ok hc ho.1
  · exact inside_ok hc ho.2


/-- Units on the common 2^896 scale. Each of the three-node blocks
uses at most one radius for each cell. We allow a radius per node. -/
def gridError : ℕ := Nat.mul 1764 rad

def fits (k j : ℕ) : Bool :=
  let a := initialBox (cm k) j
  let c := center k j
  let v := Nat.mul ticks (cent tableTotal k j)
  Nat.ble (Nat.add (Nat.mul c S) (Nat.mul gridError scale))
    (Nat.add S (Nat.mul (Nat.add a.lo v) scale)) &&
  Nat.ble (Nat.mul (Nat.add (Nat.add a.hi v) gridError) scale) (Nat.mul (Nat.add c 1) S)

set_option maxHeartbeats 0 in
theorem final_comparisons : checkTab fits = true := by decide +kernel

lemma comparison {k j : ℕ} (hk : k < 22) (hj : j ≤ 128) :
    let a := initialBox (cm k) j
    let c := center k j
    let v := (ticks:ℝ) * cent tableTotal k j
    ((c:ℝ)-1)*(S:ℝ) ≤ ((a.lo:ℝ) + v - gridError) * scale ∧
      ((a.hi:ℝ) + v + gridError) * scale ≤ ((c:ℝ)+1)*(S:ℝ) := by
  let a := initialBox (cm k) j
  let c := center k j
  let v := ticks * cent tableTotal k j
  have h := tab_ok final_comparisons hk hj
  change (Nat.ble (c*S + gridError*scale) (S+(a.lo+v)*scale) &&
    Nat.ble ((a.hi+v+gridError)*scale) ((c+1)*S)) = true at h
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  have hl := Nat.cast_le (α:=ℝ) |>.mpr h.1
  have hu := Nat.cast_le (α:=ℝ) |>.mpr h.2
  unfold v at hl hu
  push_cast at hl hu
  change ((c:ℝ)-1)*(S:ℝ) ≤ ((a.lo:ℝ) + (ticks:ℝ)*cent tableTotal k j - gridError) * scale ∧ _
  exact ⟨by linarith only [hl],hu⟩

end Whole.Grid.K
