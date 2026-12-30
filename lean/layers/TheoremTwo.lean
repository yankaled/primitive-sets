import Band
import RangePad
import RangeShift
import RangeIdeal
import Verified

namespace Whole.Verified
open RangeOpt

/-- Theorem 2, with the permitted prime cutoff explicit. Taking p = 2
gives the ordinary layers by all_rough. -/
theorem theorem_two {p a N : ℕ} {s h : ℝ} (hp : p.Prime) (ha : 1 ≤ a) (han : a ≤ N)
    (hs : 1 ≤ s) (hh : 0 ≤ h) :
    (∃ A, WinsOn p a N (wt s h) A) ∧
    (∀ A, WinsOn p a N (wt s h) A → ∃ j, a ≤ j ∧ j ≤ N ∧ A = rough p j) := by
  refine ⟨RangeOpt.attained p a N hs hh, ?_⟩
  intro A hw
  have sm := bounded_sum (p:=p) (a:=a) (N:=N) hs hh
  obtain ⟨hi,hb,hc,ho,he⟩ := pad ha han hh hw sm (wins_mask hw)
  have sh := RangeOpt.shift hh hi hb hc sm ho
  obtain ⟨j,l,u,e⟩ := band_class hp ha han hs hh hi hb hc sm ho sh
    (comparison_of_brackets hs brackets)
  exact ⟨j,l,u,he.symm.trans e⟩

theorem ordinary_band {a N : ℕ} {s h : ℝ} (ha : 1 ≤ a) (han : a ≤ N)
    (hs : 1 ≤ s) (hh : 0 ≤ h) :
    (∃ A, WinsOn 2 a N (wt s h) A) ∧
    (∀ A, WinsOn 2 a N (wt s h) A → ∃ j, a ≤ j ∧ j ≤ N ∧ A = layer j) := by
  simpa only [all_rough] using theorem_two Nat.prime_two ha han hs hh

end Whole.Verified

