import RangeBase
open Set
noncomputable section
namespace Whole.RangeOpt
variable {p a N : ℕ} {s h : ℝ} {A : Set ℕ}

lemma bounded_sum (hs : 1 ≤ s) (hh : 0 ≤ h) : Summable (masked p a N s h) := by
  classical
  have hsum (j : ℕ) : Summable ((rough p j).indicator (wt s h)) :=
    summable_subtype_iff_indicator.mp ((baseSum p).converges j hs hh)
  apply (summable_sum (s := Finset.range (N+1)) (fun i _ => hsum i)).of_nonneg_of_le
  · exact indicator_nonneg (fun n _ => wt_nonneg s hh n)
  intro n
  have nn (j : ℕ) (_ : j ∈ Finset.range (N+1)) : 0 ≤ (rough p j).indicator (wt s h) n :=
    indicator_nonneg (fun i _ => wt_nonneg s hh i) _
  by_cases hn : n ∈ allowed p a N
  · have he : n ∈ rough p (rank n) := ⟨⟨hn.1,rfl⟩,hn.2.2.2⟩
    unfold masked
    rw [indicator_of_mem hn]
    exact (indicator_of_mem he (wt s h)).symm.le.trans (Finset.single_le_sum nn (Finset.mem_range.mpr (Nat.lt_succ_of_le hn.2.2.1)))
  · rw [masked,indicator_of_notMem hn]
    exact Finset.sum_nonneg nn

lemma restrict_mass (A : Set ℕ) :
    mass (masked p a N s h) A = mass (wt s h) (A ∩ allowed p a N) := by
  unfold mass masked
  apply tsum_congr
  intro n
  by_cases ha : n ∈ A
  · rw [indicator_of_mem ha]
    by_cases hb : n ∈ allowed p a N
    · rw [indicator_of_mem hb, indicator_of_mem (show n ∈ A ∩ allowed p a N from ⟨ha,hb⟩)]
    rw [indicator_of_notMem hb, indicator_of_notMem (show n ∉ A ∩ allowed p a N from fun h => hb h.2)]
  rw [indicator_of_notMem ha,indicator_of_notMem (show n ∉ A ∩ allowed p a N from fun h => ha h.1)]

lemma wins_mask (hw : WinsOn p a N (wt s h) A) : Wins (masked p a N s h) A := by
  refine ⟨hw.1,fun B hb => ?_⟩
  rw [restrict_mass,restrict_mass,inter_eq_self_of_subset_left hw.2.1]
  exact hw.2.2 _ ⟨fun n hn => hb.1 n hn.1,fun m hm n hn => hb.2 m hm.1 n hn.1⟩ inter_subset_right

theorem attained (p a N : ℕ) (hs : 1 ≤ s) (hh : 0 ≤ h) :
    ∃ A, WinsOn p a N (wt s h) A := by
  obtain ⟨A,hA,ha⟩ := exists_winner (bounded_sum (p:=p) (a:=a) (N:=N) hs hh)
    (indicator_nonneg (fun n _ => wt_nonneg s hh n))
  refine ⟨A ∩ allowed p a N,⟨fun n hn => hA.1 n hn.1,fun m hm n hn => hA.2 m hm.1 n hn.1⟩,
    inter_subset_right,fun B hb hs' => ?_⟩
  have t := ha B hb
  rwa [restrict_mass,restrict_mass,inter_eq_self_of_subset_left hs'] at t
end Whole.RangeOpt

