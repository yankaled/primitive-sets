import KCertificate
import KClose
import EndpointResult

/-! The same public statements as the compiler-assisted proof.
The grid now follows entirely from kernel reduction of integer certificates. -/
namespace Whole.Verified

theorem numerical : Grid.Elementary :=
  Grid.K.elementary Grid.K.tableTotal_ok

theorem finite_signs : Small.FiniteSigns :=
  Checked.finite_signs (Grid.elementary_arithmetic numerical)

theorem lemma_six {r m : ℕ}
    (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (hnext : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (small : m < 11) (ℓ : ℕ) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + Real.log r ∧
      ∀ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi :=
  Checked.lemma_six_elementary numerical hr hm hrm hnext small ℓ

theorem brackets : Brackets :=
  Five.brackets_of_small Checked.expansion finite_signs

theorem theorem_one {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) : Main s h hs :=
  Checked.from_elementary numerical hs hh

/-- Every primitive set attaining the global maximum is an entire layer,
also when two or more layers tie. -/
theorem winners {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) (A : Set ℕ) :
    Wins (wt s h) A ↔ ∃ j, 1 ≤ j ∧ j ≤ J s hs ∧ A = layer j ∧
      ∀ k, 1 ≤ k → k ≤ J s hs → mass (wt s h) (layer k) ≤ mass (wt s h) (layer j) :=
  (theorem_one hs hh).2 A

open Filter Set Topology Eight

/-- At the actual threshold, the primes and a composite layer both
win over all primitive sets. Every other winner is a whole layer in
the bounded rank window of Theorem 8. -/
theorem endpoint_winners :
    ∃ y M : ℝ, Root y ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      let w := wt (1+u) (threshold (1+u))
      Wins w (layer 1) ∧ (∃ j, 2 ≤ j ∧ Wins w (layer j)) ∧
      ∀ A, Wins w A → A ≠ layer 1 →
        ∃ k, 2 ≤ k ∧ A = layer k ∧ |(k:ℝ) - R y (time u)| ≤ M := by
  obtain ⟨y,hy,_⟩ := unique_root
  obtain ⟨M,hM⟩ := all_tied_ranks hy
  refine ⟨y,M,hy,?_⟩
  filter_upwards [time_lim.eventually (tie_exists farhi_anchor), self_mem_nhdsWithin, hM]
    with u ht hu hb
  have hp : 0 < u := hu
  obtain ⟨j,hj⟩ := ht
  have hpos := hj.pos
  have eq := hj.eq
  have best := hj.best
  have jr := hj.rank
  simp only [W, eps_time hp, U, all_rough] at hpos eq best
  let w := wt (1+u) (threshold (1+u))
  have hs : 1 < 1+u := by linarith
  have hm := theorem_one hs hpos.le
  have hw : Wins w (layer 1) := by
    apply (hm.2 _).mpr
    refine ⟨1,le_rfl,(first_cut hs).1.1,rfl,?_⟩
    intro k hk _
    by_cases he : k = 1
    · subst k
      exact le_rfl
    exact (best k (by omega)).trans_eq eq
  refine ⟨hw,⟨j,jr,layer_primitive (by omega),?_⟩,?_⟩
  · exact fun B hB => (hw.2 B hB).trans_eq eq.symm
  intro A hA hn
  obtain ⟨k,hk,_,rfl,_⟩ := (hm.2 A).mp hA
  have ne : k ≠ 1 := by rintro rfl; exact hn rfl
  refine ⟨k,by omega,rfl,hb k (by omega) ?_⟩
  simp only [U, all_rough]
  exact le_antisymm (hw.2 _ hA.1) (hA.2 _ hw.1)

end Whole.Verified
