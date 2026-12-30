import KProof

/-! Shifting the first power by x multiplies the generating series by exp(xz).
The proof works directly with the coefficient recurrence. -/
namespace Whole.Grid.K
open Finset

noncomputable def momentPart (x : ℝ) (k : ℕ) := x^k / (k.factorial:ℝ)
noncomputable def shiftSum (f : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), momentPart x k * series f (n-k)

private theorem moment_succ (x : ℝ) (k : ℕ) :
    (↑(k+1 : ℕ):ℝ)*momentPart x (k+1) = x*momentPart x k := by
  rw [momentPart,momentPart,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hp : 0 < (↑(k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  field_simp

private theorem tri_extend (n k : ℕ) (hk : k ≤ n) (f : ℕ → ℝ) :
    ∑ a ∈ range (n-k+1), f a = ∑ a ∈ range (n+1), if k+a ≤ n then f a else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

private theorem tri_swap (f g h : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), f k * ∑ a ∈ range (n-k+1), g a * h (n-k-a)) =
      ∑ a ∈ range (n+1), g a * ∑ k ∈ range (n-a+1), f k * h (n-a-k) := by
  have rewrite_tri (b c : ℕ → ℝ) :
      (∑ k ∈ range (n+1), b k * ∑ a ∈ range (n-k+1), c a * h (n-k-a)) =
      ∑ k ∈ range (n+1), ∑ a ∈ range (n+1),
        if k+a ≤ n then b k*(c a*h (n-k-a)) else 0 := by
    apply sum_congr rfl
    intro k hk
    rw [Finset.mul_sum,tri_extend n k (by have := mem_range.mp hk; omega)]
  rw [rewrite_tri,rewrite_tri,sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro k _
  rw [add_comm k a,show n-k-a = n-a-k by omega,mul_left_comm (f k)]

private theorem coeff_rule (f : ℕ → ℝ) (n : ℕ) :
    (↑(n+1 : ℕ):ℝ)*series f (n+1) =
      ∑ a ∈ range (n+1), f a * series f (n-a) := by
  rw [series,mul_div_cancel₀ _ (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0)]

theorem shiftSum_rule (f : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (↑(n+1:ℕ):ℝ) * shiftSum f x (n+1) =
      x * shiftSum f x n + ∑ a ∈ range (n+1), f a * shiftSum f x (n-a) := by
  let A (k : ℕ) := (k:ℝ)*momentPart x k * series f (n+1-k)
  let B (k : ℕ) := momentPart x k * (↑(n+1-k:ℕ) * series f (n+1-k))
  have he : (↑(n+1:ℕ):ℝ) * shiftSum f x (n+1) =
      (∑ k ∈ range (n+1+1), A k) + ∑ k ∈ range (n+1+1), B k := by
    rw [shiftSum,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold A B
    rw [Nat.cast_sub h]
    ring
  rw [he]
  congr 1
  · rw [sum_range_succ',show A 0 = 0 by simp [A],add_zero,shiftSum,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    unfold A
    rw [moment_succ,Nat.succ_sub_succ_eq_sub,mul_assoc]
  · rw [sum_range_succ,show B (n+1) = 0 by simp [B],add_zero]
    refine Eq.trans ?_ (tri_swap (momentPart x) f (series f) n)
    apply sum_congr rfl
    intro k hk
    unfold B
    rw [show n+1-k = n-k+1 by have := mem_range.mp hk; omega,coeff_rule]

theorem series_shift {f g : ℕ → ℝ} {x : ℝ} (h₀ : g 0 = f 0 + x)
    (hs : ∀ k : ℕ, g (k+1) = f (k+1)) (n : ℕ) :
    series g n = shiftSum f x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [shiftSum,momentPart,series]
    | succ n =>
      apply mul_left_cancel₀ (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0)
      rw [coeff_rule,shiftSum_rule,sum_range_succ',sum_range_succ',h₀,Nat.sub_zero,
        ih n (by omega)]
      have he : (∑ a ∈ range n, g (a+1) * series g (n-(a+1))) =
          ∑ a ∈ range n, f (a+1) * shiftSum f x (n-(a+1)) :=
        sum_congr rfl fun a _ => by rw [hs,ih (n-(a+1)) (by omega)]
      rw [he]
      ring

end Whole.Grid.K
