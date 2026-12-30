import RangeBase

/-! Padding the ideal by the ranks below the prescribed interval forces its
boundary into the desired ranks. Restricting that boundary to the allowed
prime factors recovers the original maximizing set. -/

open Set
namespace Whole.RangeOpt

def padded (a : ℕ) (A : Set ℕ) := below A ∪ {n | n ≠ 0 ∧ rank n < a}

private lemma rank_lt_of_proper {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hne : d ≠ n) :
    rank d < rank n := by
  obtain ⟨k, rfl⟩ := hd
  have hk := right_ne_zero_of_mul hn
  rw [Last.rank_mul (left_ne_zero_of_mul hn) hk]
  have hr : rank k ≠ 0 := by
    intro h
    have e := Last.one_of_rank (x := k) ⟨hk,h⟩
    exact hne (by rw [e, mul_one])
  omega

theorem pad {p a N : ℕ} {s h : ℝ} {A : Set ℕ} (ha : 1 ≤ a) (han : a ≤ N)
    (hh : 0 ≤ h) (hw : WinsOn p a N (wt s h) A) (sum : Summable (masked p a N s h))
    (win : Wins (masked p a N s h) A) :
    IdealOK (padded a A) ∧ Last.Band (padded a A) a N ∧ Clean p a (padded a A) ∧
    Optimal (masked p a N s h) (padded a A) ∧ boundary (padded a A) ∩ allowed p a N = A := by
  have belowA := below_ok hw.1
  have ok : IdealOK (padded a A) := by
    refine ⟨?_, Or.inl belowA.2.1, ?_⟩
    · rintro (h0|h0)
      · exact belowA.1 h0
      exact h0.1 rfl
    intro n d hn hd
    rcases hn with hb|hl
    · exact Or.inl (belowA.2.2 hb hd)
    by_cases e : d = n
    · subst d
      exact Or.inr hl
    exact Or.inr ⟨ne_zero_of_dvd_ne_zero hl.1 hd,
      (rank_lt_of_proper hl.1 hd e).trans hl.2⟩
  have band : Last.Band (padded a A) a N := by
    refine ⟨fun _ hn hr => Or.inr ⟨hn,hr⟩, ?_⟩
    intro n hn
    rcases hn with (rfl|⟨m,hm,hd,he⟩)|hl
    · have h1 : rank 1 = 0 := by simp [rank]
      omega
    · have hm' := hw.2.1 hm
      exact (rank_lt_of_proper hm'.1 hd he).trans_le hm'.2.2.1
    exact hl.2.trans_le han
  have clean : Clean p a (padded a A) := by
    intro n hn hr q hq hq'
    rcases hn with (rfl|⟨m,hm,hd,_⟩)|hl
    · exact (hq.not_dvd_one hq').elim
    · exact (hw.2.1 hm).2.2.2 q hq (dvd_trans hq' hd)
    exact (hl.2.not_ge hr).elim
  have sub : A ⊆ boundary (padded a A) := by
    intro n hn
    have hb := below_subset hw.1 hn
    refine ⟨⟨hb.1.1, fun q d hq he => Or.inl (hb.1.2 q d hq he)⟩, ?_⟩
    exact fun h => h.elim hb.2 (fun hl => hl.2.not_ge (hw.2.1 hn).2.1)
  have nn : ∀ n, 0 ≤ masked p a N s h n := Set.indicator_nonneg (fun _ _ => wt_nonneg s hh _)
  refine ⟨ok, band, clean, ?_, ?_⟩
  · intro J hj
    rw [value_boundary sum hj, value_boundary sum ok]
    exact (win.2 _ (boundary_primitive hj)).trans (mass_mono sum nn sub)
  refine Set.Subset.antisymm (fun n hn => ?_) (fun _ h => ⟨sub h,hw.2.1 h⟩)
  by_contra hna
  have bp := boundary_primitive ok
  apply not_lt_of_ge (win.2 _ bp)
  apply (sum.indicator A).tsum_lt_tsum (i := n) _ _ (sum.indicator _)
  · intro i
    by_cases hi : i ∈ A
    · simp [hi, sub hi]
    rw [indicator_of_notMem hi]
    exact Set.indicator_nonneg (fun i _ => nn i) _
  · rw [indicator_of_notMem hna, indicator_of_mem hn.1, masked, indicator_of_mem hn.2]
    exact wt_pos s hh (bp.1 n hn.1)

end Whole.RangeOpt

