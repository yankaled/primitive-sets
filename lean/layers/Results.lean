import LemmaFive
import GridEvaluation
import Expansion
import Constants

/-! The numerical status of the main classification. -/
namespace Whole.Checked

theorem expansion : Small.TailExpansion :=
  Small.Six.tail_of_ranges XCert.ranges

theorem lemma_six (num : Grid.Evaluations) {r m : ℕ}
    (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (hnext : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (small : m < 11) (ℓ : ℕ) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + Real.log r ∧
      ∀ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi :=
  Small.interval expansion (Grid.signs num) hr hm hrm hnext small ℓ

/-- The only extra hypothesis is the numerical evaluation of 22 rows. -/
theorem classification (num : Grid.Evaluations)
    {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) : Main s h hs :=
  Five.main_of_small expansion (Grid.signs num) hs hh

theorem finite_signs (arith : Grid.Arithmetic) : Small.FiniteSigns :=
  Grid.signs (Grid.evaluations arith)

theorem small_cutoffs (arith : Grid.Arithmetic) {r m : ℕ}
    (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (hnext : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (small : m < 11) (ℓ : ℕ) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + Real.log r ∧
      ∀ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi :=
  lemma_six (Grid.evaluations arith) hr hm hrm hnext small ℓ

theorem theorem_one (arith : Grid.Arithmetic)
    {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) : Main s h hs :=
  classification (Grid.evaluations arith) hs hh

end Whole.Checked
