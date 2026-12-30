import KHeadProof
import KCoverProof

noncomputable section
namespace Whole.Grid.K

open Finset Small
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048

lemma acc_eq (p : PP) (k j : ℕ) :
    acc p k j 5965 = approxValue (p (Fixed.cutoff k)) ((Fixed.height k:ℝ)/100) j := by
  exact sum_bij (fun i _ => (i:ℤ)-5880)
    (fun i hi => by rw [mem_range] at hi; rw [window,mem_Icc]; dsimp only; omega)
    (fun _ _ _ _ h => by dsimp only at h; omega)
    (fun z hz => by
      rw [window,mem_Icc] at hz
      refine ⟨(z+5880).toNat,mem_range.mpr (by omega),by dsimp only; omega⟩)
    (fun _ _ => rfl)

lemma values {p : PP} (hc : Covers 4201 5965 [tableTotal])
    (hs : Side p) {k j : ℕ} (hk : k < 22) (hj : j ≤ 128) :
    let x := approxValue (p (Fixed.cutoff k)) ((Fixed.height k:ℝ)/100) j
    ((center k j:ℝ)-1 ≤ scale*x ∧ (scale:ℝ)*x ≤ (center k j:ℝ)+1) := by
  dsimp only
  rw [←acc_eq]
  have h := Covers.sound hs hc le_rfl hk hj
  unfold Enclosed at h
  have ge : ((5965:ℕ):ℝ) - ((4201:ℕ):ℝ) = (↑(1764:ℕ):ℝ) := by norm_num
  have ef : (↑(1764:ℕ):ℝ) * rad = (gridError:ℝ) := (Nat.cast_mul _ _).symm
  have ec : cells [tableTotal] k j = cent tableTotal k j := by rw [cells_cons]; exact Nat.add_zero _
  rw [ge,ef,ec,abs_le] at h
  have ha := initial_ok hs hk hj
  have hl : ((initialBox (cm k) j).lo:ℝ) + (ticks:ℝ)*cent tableTotal k j - gridError ≤
      (S:ℝ)*acc p k j 5965 := by linarith only [ha.1,h.1]
  have hu : (S:ℝ)*acc p k j 5965 ≤
      ((initialBox (cm k) j).hi:ℝ) + (ticks:ℝ)*cent tableTotal k j + gridError := by
    linarith only [ha.2,h.2]
  have h1 := (comparison hk hj).1.trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg scale))
  have h2 := (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg scale)).trans (comparison hk hj).2
  constructor
  · apply le_of_mul_le_mul_right _ Spos
    exact h1.trans_eq (by ring)
  · apply le_of_mul_le_mul_right _ Spos
    exact (show (scale:ℝ)*acc p k j 5965*S = S*acc p k j 5965*scale by ring).trans_le h2

open Fixed in
theorem elementary (hc : Covers 4201 5965 [tableTotal]) : Elementary := by
  have h (k : ℕ) (hk : k < 22) (j : ℕ) (hj : j ≤ 128) :
      Within (Fixed.cutoff k) ((height k:ℝ)/100) j (center k j) :=
    ⟨(values hc (p:=lowerPower) (Or.inl rfl) hk hj).1,
      (values hc (p:=upperPower) (Or.inr rfl) hk hj).2⟩
  constructor
  · intro i hi j hj
    have h1 := h (2*i) (by omega) j hj
    have h2 := h (2*i+1) (by omega) j hj
    rw [(heights i hi).1,Fixed.cutoff,if_pos (by omega)] at h1
    rw [(heights i hi).2,Fixed.cutoff,if_pos (by omega)] at h2
    exact ⟨h1,h2⟩
  · intro m hm j hj
    have hx : band m < 11 := by rcases hm with rfl|rfl|rfl <;> decide
    have e : Fixed.cutoff (2*band m) = m ∧ Fixed.cutoff (2*band m+1) = m ∧
        (height (2*band m):ℝ)/100 = lo m ∧ (height (2*band m+1):ℝ)/100 = hi m := by
      rcases hm with rfl|rfl|rfl <;> norm_num [Fixed.cutoff,band,height,ordinates,lo,hi]
    have h1 := h (2*band m) (by omega) j hj
    have h2 := h (2*band m+1) (by omega) j hj
    rw [e.1,e.2.2.1] at h1
    rw [e.2.1,e.2.2.2] at h2
    exact ⟨h1,h2⟩

end Whole.Grid.K
