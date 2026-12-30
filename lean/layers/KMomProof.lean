import KExpProof
import KMomCert

/-! A geometric Horner recurrence gives all prefix moments. Each
coefficient is an exact natural power. Divide by the common denominator
only after multiplying by the terminal exponential. -/
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024
open Real Finset
namespace Whole.Grid.K
namespace Moments

lemma fact_eq (k : ℕ) : fact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (k+1)*fact k = _
    rw [ih,Nat.factorial_succ]

lemma ratio_ok : ratio.Ok (Real.exp (-(1/14))) := by
  have h := negExp_ok (unit_ok.div 14 (by decide))
  simpa only [Nat.cast_ofNat,ratio] using h

lemma base_ok : base.Ok (Real.exp (-120)) := by
  have h := negExp_ok (unit_ok.smul 120)
  simpa only [Nat.cast_ofNat,one_mul,base] using h

def summand (k j n : ℕ) : ℝ :=
  (↑(4200-n:ℕ):ℝ)^k * Real.exp (-((j:ℝ)-1-(n:ℝ))/14)

lemma sum_step (k j : ℕ) :
    ∑ n ∈ range (j+1), summand k (j+1) n =
    (∑ n ∈ range j, summand k j n) * Real.exp (-(1/14)) + (↑(4200-j:ℕ):ℝ)^k := by
  rw [sum_range_succ,Finset.sum_mul]
  congr 1
  · apply sum_congr rfl
    intro n _
    rw [summand,summand,mul_assoc,← exp_add,Nat.cast_succ]
    congr 2
    ring
  simp [summand]

lemma part_ok (k j : ℕ) : (part k j).Ok (∑ n ∈ range j, summand k j n) := by
  induction j with
  | zero =>
    rw [sum_range_zero]
    change (I.mk 0 0).Ok (0:ℝ)
    simp [I.Ok]
  | succ j ih =>
    rw [sum_step]
    have h := unit_ok.smul ((4200-j)^k)
    rw [Nat.cast_pow,one_mul] at h
    exact (ih.mul ratio_ok).add h

lemma denom_ok (k : ℕ) : 0 < 14^(k+1)*fact k := by
  rw [fact_eq]
  exact Nat.mul_pos (by positivity) (Nat.factorial_pos _)

lemma identify (k n : ℕ) :
    summand k 4201 n * Real.exp (-120) / (↑(14^(k+1)*fact k:ℕ):ℝ) =
    time ((n:ℤ)-5880) / 14 * ((↑(4200-n:ℕ):ℝ)/14)^k / (k.factorial:ℝ) := by
  rw [summand,mul_assoc,← Real.exp_add,Whole.Grid.time,Int.cast_sub,Int.cast_natCast,
    Int.cast_ofNat,Nat.cast_ofNat]
  rw [show -((4201:ℝ)-1-n)/14 + -120 = (n-5880)/14 by ring]
  rw [fact_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_pow]
  ring

theorem raw_ok (k : ℕ) : (raw k).Ok (∑ n ∈ range 4201,
    (time ((n:ℤ)-5880) / 14) * ((((4200-n:ℕ):ℝ)/14)^k / (k.factorial:ℝ))) := by
  have h := ((part_ok k 4201).mul base_ok).div _ (denom_ok k)
  rw [Finset.sum_mul,Finset.sum_div] at h
  have he : (∑ n ∈ range 4201, summand k 4201 n * exp (-120) / (↑(14^(k+1)*fact k:ℕ):ℝ)) =
      ∑ n ∈ range 4201, time ((n:ℤ)-5880) / 14 * (((↑(4200-n:ℕ):ℝ)/14)^k / (k.factorial:ℝ)) :=
    sum_congr rfl fun n _ => (identify k n).trans (mul_div_assoc ..)
  rw [he] at h
  exact h

lemma ext {a b : I} (hl : a.lo = b.lo) (hu : a.hi = b.hi) : a = b := by
  cases a
  cases b
  simp_all

lemma endpoint (k : ℕ) (hk : k ≤ 128) :
    raw k = mom k ∧ (mom k).hi ≤ (mom k).lo + 2^476 := by
  have h := checked k hk
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨ext (Nat.eq_of_beq_eq_true h.1.1) (Nat.eq_of_beq_eq_true h.1.2),Nat.ble_eq.mp h.2⟩

end Moments

theorem mom_ok (k : ℕ) (hk : k ≤ 128) : (mom k).Ok (∑ n ∈ Finset.range 4201,
    (time ((n:ℤ)-5880) / 14) * ((((4200-n:ℕ):ℝ)/14)^k / (k.factorial:ℝ))) := by
  rw [← (Moments.endpoint k hk).1]
  exact Moments.raw_ok k

theorem mom_width (k : ℕ) (hk : k ≤ 128) :
    ((mom k).hi:ℝ)/S - ((mom k).lo:ℝ)/S ≤ 1/2^420 := by
  have hu : ((mom k).hi:ℝ) ≤ ((mom k).lo:ℝ) + 2^476 := by
    exact_mod_cast (Moments.endpoint k hk).2
  rw [← sub_div,div_le_iff₀ Spos,sub_le_iff_le_add,CE.scale_pow]
  norm_num
  linarith

end Whole.Grid.K
