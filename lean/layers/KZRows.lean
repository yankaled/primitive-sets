import KZBox
import KZWeights

/-! The fixed-point enclosure of the positive and negative parts
of the Euler transform. Both include a charge for every omitted term. -/
noncomputable section
set_option exponentiation.threshold 1024
open Real Finset
namespace Whole.Grid.K.Z
variable {s : ℝ} {v : I}

def ExpWorks : Prop := ∀ {a : I} {x : ℝ}, a.Ok x → (negExp a).Ok (Real.exp (-x))
def LogWorks : Prop := ∀ {a : I} {x : ℝ}, a.Ok x → S ≤ 2*a.lo → (logOne a).LogOK (Real.log x)

lemma root_ok (ee : ExpWorks) (el : LogWorks) (hv : v.Ok s) (r : ℕ) :
    (root v r).Ok (((r:ℝ)+1)^(-s)) := by
  have ha : (unit.smul (r+1)).Ok ((r:ℝ)+1) := by
    simpa only [one_mul,Nat.cast_add,Nat.cast_one] using unit_ok.smul (r+1)
  have hp : S ≤ 2*(unit.smul (r+1)).lo := by
    change S ≤ 2*(S*(r+1))
    exact (Nat.le_mul_of_pos_right S (Nat.succ_pos r)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hl := el ha hp
  have hg := gap_ok (show (logOne _).Ok (Real.log ((r:ℝ)+1)+1) from hl)
    unit_ok (le_add_of_nonneg_left (Real.log_nonneg (by simp)))
  rw [add_sub_cancel_right] at hg
  rw [Real.rpow_def_of_pos (by positivity : 0 < (r:ℝ)+1),mul_neg]
  exact ee (hg.mul hv)

lemma partial_ok (ee : ExpWorks) (el : LogWorks) (hv : v.Ok s) (k b m : ℕ) :
    (partialRow v k b m).Ok
      (∑ i ∈ range m, ((idx i b:ℝ)+1)^(-(k*s)) * tail (idx i b+1)) := by
  induction m with
  | zero =>
    rw [sum_range_zero]
    change (⟨0,0⟩:I).Ok 0
    simp [I.Ok]
  | succ m ih =>
    rw [sum_range_succ,show -((k:ℝ)*s) = -s*k by ring]
    have hh := ((root_ok ee el hv (idx m b)).pow k).smul (tail (idx m b+1))
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (idx m b:ℝ)+1)] at hh
    rw [show -s*(k:ℝ) = -(k*s) by ring] at hh ⊢
    exact ih.add hh

lemma tail_ok {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 400/(2:ℝ)^240) :
    (⟨0,Nat.mul 400 (Nat.pow 2 656)⟩:I).Ok x := by
  constructor
  · rw [Nat.cast_zero]; exact mul_nonneg Spos.le hl
  · apply (mul_le_mul_of_nonneg_left hu Spos.le).trans
    change (↑((2:ℕ)^896):ℝ)*(400/2^240) ≤ (↑(400*2^656:ℕ):ℝ)
    norm_num

lemma row_ok (ee : ExpWorks) (el : LogWorks) (hv : v.Ok s) (hs : 1 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) (b : ℕ) :
    (row v k b).Ok (∑ i ∈ range 200, entry (k*s) (idx i b)) := by
  have h := (partial_ok ee el hv k b (stop k)).div (2^400) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,Finset.sum_div] at h
  have he : (∑ i ∈ range (stop k), entry (k*s) (idx i b)) =
      ∑ i ∈ range (stop k), ((idx i b:ℝ)+1)^(-(k*s))*tail (idx i b+1)/(2:ℝ)^400 := by
    exact sum_congr rfl fun _ _ => by rw [entry,← mul_div_assoc]
  rw [← sum_range_add_sum_Ico _ (stop_spec k).1,he]
  obtain ⟨hn,hb⟩ := omitted_sum hs hk b
  exact h.add (tail_ok hn hb)

lemma cover (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 1/(2:ℝ)^400) :
    (⟨0,Nat.pow 2 496⟩:I).Ok x := by
  constructor
  · rw [Nat.cast_zero]; exact mul_nonneg Spos.le hl
  · apply (mul_le_mul_of_nonneg_left hu Spos.le).trans
    change (↑((2:ℕ)^896):ℝ)*(1/2^400) ≤ (↑((2:ℕ)^496):ℝ)
    norm_num

lemma numerator_ok (ee : ExpWorks) (el : LogWorks) (hv : v.Ok s) (hs : 1 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) (hks : 1 < (k:ℝ)*s) :
    (numerator v k).Ok (etaSum (k*s) 400) ∧
    (numerator v k).Ok (etaSum (k*s) 400 + 1/2^400) := by
  have h := (etaSum_pos hks (by decide : 0 < 400)).le
  rw [decompose] at h
  have hr := gap_ok (row_ok ee el hv hs hk 0) (row_ok ee el hv hs hk 1) (sub_nonneg.mp h)
  rw [← decompose] at hr
  have h0 := hr.add (cover 0 le_rfl (by positivity))
  rw [add_zero] at h0
  exact ⟨h0,hr.add (cover _ (by positivity) le_rfl)⟩

lemma denominator_ok (ee : ExpWorks) (el : LogWorks) (hv : v.Ok s)
    {k : ℕ} (hks : 1 < (k:ℝ)*s) :
    (denominator v k).Ok (1-(2:ℝ)^(1-k*s)) := by
  have h := ((root_ok ee el hv 1).pow k).smul 2
  rw [Nat.cast_one,one_add_one_eq_two,Nat.cast_ofNat,← Real.rpow_mul_natCast
    (by norm_num : (0:ℝ) ≤ 2),show -s*(k:ℝ) = -(k*s) by ring] at h
  apply gap_ok unit_ok _ (sub_nonneg.mp (eta_denom hks).le)
  rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,mul_comm]
  exact h

end Whole.Grid.K.Z
