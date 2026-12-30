import FiveDualRows

/-! Conversion of the finite witnesses into bounds on real linear functionals. -/
noncomputable section
open Real Finset
namespace Whole.Five.Dual

def valid (u : Vec) (n : ℕ) := u.all (fun q => decide (1 ≤ q.1 ∧ q.1 ≤ n)) = true

def part (u : Vec) (i : ℕ) : ℝ := dot u (fun j => if j = i then 1 else 0)
def weight (u v : Vec) (i : ℕ) := part u i - part v i

variable {n : ℕ} {u v : Vec}

theorem part_nn (u : Vec) (i : ℕ) : 0 ≤ part u i := Nat.cast_nonneg _

theorem part_sum (hu : valid u n) (f : ℕ → ℕ) :
    ∑ i ∈ Icc 1 n, part u i * (f i:ℝ) = (dot u f:ℝ) := by
  induction u with
  | nil => simp [part,dot]
  | cons q u ih =>
    obtain ⟨i,c⟩ := q
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hu
    have hi : i ∈ Icc 1 n := mem_Icc.mpr hu.1
    have he (j : ℕ) : part ((i,c)::u) j = (if i = j then (c:ℝ) else 0) + part u j := by
      by_cases hj : i = j <;> simp [part,dot,hj]
    simp_rw [he,add_mul]
    rw [sum_add_distrib,ih hu.2,dot,Nat.cast_add,Nat.cast_mul]
    congr 1
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]

theorem weight_sum (hu : valid u n) (hv : valid v n) (f : ℕ → ℕ) :
    ∑ i ∈ Icc 1 n, weight u v i * (f i:ℝ) = (dot u f:ℝ) - (dot v f:ℝ) := by
  simp only [weight,sub_mul,sum_sub_distrib,part_sum hu,part_sum hv]

theorem den_pos : 0 < (den:ℝ) := by norm_num [den]

theorem weight_total (hu : valid u n) (hv : valid v n)
    (hc : dot u id = den*n + dot v id) :
    ∑ i ∈ Icc 1 n, weight u v i * (i:ℝ) = (den:ℝ)*n := by
  have he := weight_sum hu hv id
  rw [hc,Nat.cast_add,Nat.cast_mul,add_sub_cancel_right] at he
  exact he

theorem weight_abs (hu : valid u n) (hv : valid v n)
    {B : ℕ} (hc : 10*(dot u (fun _ => 1)+dot v (fun _ => 1)) ≤ den*B) :
    ∑ i ∈ Icc 1 n, |weight u v i| ≤ (den:ℝ)*B/10 := by
  have hu' := part_sum hu (fun _ => 1)
  have hv' := part_sum hv (fun _ => 1)
  simp only [Nat.cast_one,mul_one] at hu' hv'
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at ht
  calc
    _ ≤ ∑ i ∈ Icc 1 n, (part u i + part v i) := by
      apply sum_le_sum
      intro i _
      unfold weight
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (part_nn _ _),abs_of_nonneg (part_nn _ _)])
    _ ≤ _ := by rw [sum_add_distrib,hu',hv']; linarith

theorem weight_log_lower (hu : valid u n) (hv : valid v n)
    {lo hi : ℕ → ℕ} {S : ℕ} (_hs : 0 < S)
    (h : ∀ i ∈ Icc 1 n, (lo i:ℝ) ≤ S*log i ∧ (S:ℝ)*log i ≤ hi i) :
    (dot u (fun i => i*lo i):ℝ) - (dot v (fun i => i*hi i):ℝ) ≤
    S * ∑ i ∈ Icc 1 n, weight u v i * i * log i := by
  rw [← part_sum hu,← part_sum hv,← sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro i hi'
  rw [Nat.cast_mul,Nat.cast_mul,weight]
  have h₁ := mul_le_mul_of_nonneg_left (h i hi').1
    (mul_nonneg (part_nn u i) (Nat.cast_nonneg i))
  have h₂ := mul_le_mul_of_nonneg_left (h i hi').2
    (mul_nonneg (part_nn v i) (Nat.cast_nonneg i))
  linarith only [h₁,h₂]

theorem weight_log_upper (hu : valid u n) (hv : valid v n)
    {lo hi : ℕ → ℕ} {S : ℕ} (_hs : 0 < S)
    (h : ∀ i ∈ Icc 1 n, (lo i:ℝ) ≤ S*log i ∧ (S:ℝ)*log i ≤ hi i) :
    S * (∑ i ∈ Icc 1 n, weight u v i * i * log i) ≤
    (dot u (fun i => i*hi i):ℝ) - (dot v (fun i => i*lo i):ℝ) := by
  have he := weight_log_lower hv hu _hs h
  have hrev : (∑ i ∈ Icc 1 n, weight v u i * i * log i) =
      -(∑ i ∈ Icc 1 n, weight u v i * i * log i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by unfold weight; ring
  rw [hrev] at he
  linarith only [he]

end Whole.Five.Dual
