import Results
import Elementary

namespace Whole.Checked

/-- A version in which the finite checks contain only elementary functions. -/
theorem from_elementary (finite : Grid.Elementary)
    {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) : Main s h hs :=
  theorem_one (Grid.elementary_arithmetic finite) hs hh

theorem lemma_six_elementary (finite : Grid.Elementary) {r m : ℕ}
    (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (hnext : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (small : m < 11) (ℓ : ℕ) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + Real.log r ∧
      ∀ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi :=
  small_cutoffs (Grid.elementary_arithmetic finite) hr hm hrm hnext small ℓ

end Whole.Checked
