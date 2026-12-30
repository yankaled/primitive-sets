import EtaDefs
import Mathlib.Data.Nat.Choose.Sum

/-! Fast evaluation of Euler's finite transform. The coefficient at r is
a signed upper tail of the binomial distribution. Pascal's identity updates
all tails when one more finite difference is added. -/
noncomputable section
open Finset
namespace Whole.Grid

def etaTail (N r : ℕ) : ℝ :=
  1 - (∑ k ∈ range (r+1), (N.choose k : ℝ)) / (2:ℝ)^N

def etaWeight (N r : ℕ) : ℝ := (-1:ℝ)^r * etaTail N r

lemma etaTail_self (N : ℕ) : etaTail N N = 0 := by
  have e : (∑ k ∈ range (N+1), (N.choose k : ℝ)) = (2:ℝ)^N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [etaTail,e,div_self (by positivity),sub_self]

lemma etaTail_step (N r : ℕ) :
    etaTail (N+1) r = etaTail N r + N.choose r / (2:ℝ)^(N+1) := by
  have e : (∑ k ∈ range (r+1), ((N+1).choose k : ℝ)) =
      2 * (∑ k ∈ range (r+1), (N.choose k : ℝ)) - N.choose r := by
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ',Nat.cast_add,sum_add_distrib,Nat.choose_zero_right,Nat.cast_one]
    have he := sum_range_succ' (fun k => (N.choose k:ℝ)) r
    rw [Nat.choose_zero_right,Nat.cast_one] at he
    have hf := sum_range_succ (fun k => (N.choose k:ℝ)) r
    linarith
  rw [etaTail,e,etaTail,pow_succ]
  field_simp
  ring

lemma etaTail_nonneg (N r : ℕ) : 0 ≤ etaTail N r := by
  induction N with
  | zero =>
    rw [etaTail,sum_range_succ']
    simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  | succ N ih =>
    rw [etaTail_step]
    exact add_nonneg ih (by positivity)

lemma etaWeight_abs_le (N r : ℕ) : |etaWeight N r| ≤ 1 := by
  rw [etaWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (etaTail_nonneg N r),etaTail]
  exact sub_le_self _ (by positivity)

private def etaTerm (s x : ℝ) (r : ℕ) := (x + r)^(-s) * (-1:ℝ)^r

private lemma etaTerm_succ (s x : ℝ) (r : ℕ) :
    etaTerm s x (r+1) = -etaTerm s (x+1) r := by
  rw [etaTerm,etaTerm,Nat.cast_add,Nat.cast_one,show x + (r + 1) = x+1+r by ring,pow_succ]
  ring

private lemma etaDiff_expansion (s x : ℝ) (N : ℕ) :
    etaDiff s N x = ∑ r ∈ range (N+1), etaTerm s x r * N.choose r := by
  induction N generalizing x with
  | zero => simp [etaDiff,etaTerm]
  | succ N ih =>
    have e : (∑ r ∈ range (N+1), etaTerm s x r * N.choose r) =
        (∑ r ∈ range (N+1), etaTerm s x (r+1) * N.choose (r+1)) + etaTerm s x 0 := by
      have he := sum_range_succ' (fun r => etaTerm s x r * N.choose r) (N+1)
      rw [sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N),
        Nat.cast_zero,mul_zero,add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at he
      exact he
    rw [etaDiff,ih,ih,e,sum_range_succ' (fun r => etaTerm s x r * (N+1).choose r)]
    simp only [Nat.choose_succ_succ',Nat.cast_add,Nat.choose_zero_right,Nat.cast_one,mul_one,
      mul_add,sum_add_distrib,etaTerm_succ,neg_mul,sum_neg_distrib]
    ring

private lemma etaSum_expansion (s : ℝ) (N : ℕ) :
    etaSum s N = ∑ r ∈ range N, etaTerm s 1 r * etaTail N r := by
  induction N with
  | zero => simp [etaSum]
  | succ N ih =>
    have e : etaSum s N = ∑ r ∈ range (N+1), etaTerm s 1 r * etaTail N r := by
      rw [sum_range_succ,etaTail_self,mul_zero,add_zero,ih]
    have step : etaSum s (N+1) = etaSum s N + etaDiff s N 1 / (2:ℝ)^(N+1) := by
      rw [etaSum,sum_range_succ,etaSum]
    rw [step,e,etaDiff_expansion,Finset.sum_div,← sum_add_distrib]
    exact sum_congr rfl fun r _ => by rw [etaTail_step,mul_add,← mul_div_assoc]

theorem etaSum_weights (s : ℝ) (N : ℕ) :
    etaSum s N = ∑ r ∈ range N, ((r:ℝ)+1)^(-s) * etaWeight N r := by
  rw [etaSum_expansion]
  exact sum_congr rfl fun r _ => by rw [etaTerm,add_comm (1:ℝ),etaWeight,mul_assoc]

theorem etaSum_formula (s : ℝ) (N : ℕ) :
    etaSum s N = ∑ r ∈ range N, ((r:ℝ)+1)^(-s) * (-1:ℝ)^r *
      (1 - (2:ℝ)^(-(N:ℝ)) * ∑ k ∈ range (r+1), (N.choose k : ℝ)) := by
  rw [etaSum_weights]
  apply sum_congr rfl
  intro r _
  rw [etaWeight,etaTail,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,
    div_eq_mul_inv,mul_comm _ ((2:ℝ)^N)⁻¹,mul_assoc]

/-- Signed numerator for the integer checker. The common denominator is 2^N. -/
def etaNumerator (N r : ℕ) : ℤ :=
  (-1:ℤ)^r * ((2:ℤ)^N - ∑ k ∈ range (r+1), (N.choose k : ℤ))

lemma etaWeight_num (N r : ℕ) :
    etaWeight N r = (etaNumerator N r : ℝ) / (2:ℝ)^N := by
  unfold etaWeight etaTail etaNumerator
  push_cast
  field_simp

lemma etaNumerator_abs_le (N r : ℕ) : |etaNumerator N r| ≤ (2:ℤ)^N := by
  have h := etaWeight_abs_le N r
  rw [etaWeight_num,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^N),
    div_le_one (by positivity)] at h
  exact_mod_cast h

theorem etaSum_int_formula (s : ℝ) (N : ℕ) :
    etaSum s N = (∑ r ∈ range N, ((r:ℝ)+1)^(-s) * etaNumerator N r) / (2:ℝ)^N := by
  rw [etaSum_weights,Finset.sum_div]
  exact sum_congr rfl fun _ _ => by rw [etaWeight_num,mul_div_assoc]

end Whole.Grid
