import Layers

/-! A finite test on every closed half-line of exponents above 1.
This supplement avoids both the large-prime estimate and the asymptotic
expansion at the small cutoffs. The finite test itself is a hypothesis. -/
open Set Filter Topology
noncomputable section
namespace Whole
open Transport
variable {s t h : ℝ} {i j k m : ℕ}

lemma ratio_block (hs : 1 < s) (hm : 3 ≤ m) (hj : j ≤ k) :
    P m s k / P m s j ≤ P 3 s k / P 3 s j := by
  induction k, hj using Nat.le_induction with
  | base => rw [div_self (P_pos hs _).ne',div_self (P_pos hs _).ne']
  | succ k _ ih =>
    have h := mul_le_mul (show P m s (k+1) / P m s k ≤ P 3 s (k+1) / P 3 s k
        from ratio_cutoff hs k hm) ih (div_pos (P_pos hs _) (P_pos hs _)).le
        (div_pos (P_pos hs _) (P_pos hs _)).le
    rwa [div_mul_div_cancel₀ (P_pos (m := m) hs k).ne',div_mul_div_cancel₀ (P_pos (m := 3) hs k).ne'] at h

lemma no_dip (hs : 1 < s) (h1 : 1 ≤ j) (hj : j < k) (hk : P 3 s k ≤ P 3 s 1) :
    P 3 s k ≤ P 3 s j := by
  by_contra! hh
  have h3 : Nat.Prime 3 := by decide
  have anti := (pure_strict h3 hs).antitone
  have up : 1 < P 3 s (j+1) / P 3 s j := by
    by_contra! hc
    have hle (n : ℕ) (hn : j ≤ n) : P 3 s n ≤ P 3 s j := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ((div_le_one (P_pos hs n)).mp ((anti hn).trans hc)).trans ih
    exact hh.not_ge (hle k hj.le)
  have hge (n : ℕ) (hn : 1 ≤ n) (hl : n ≤ j) : P 3 s 1 ≤ P 3 s n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      have hlt := (one_lt_div (P_pos (m := 3) hs n)).mp
        (up.trans_le (anti (show n ≤ j by omega)))
      exact (ih (by omega)).trans hlt.le
  exact hh.not_ge (hk.trans (hge _ h1 le_rfl))

lemma pass_exponent (ht : 1 < t) (hs : t ≤ s) (hm : m.Prime) (hj : j < k)
    (hle : P m t k ≤ P m t j) : P m s k ≤ P m s j := by
  let g := k-j
  have hg : 0 < g := by unfold g; omega
  have ha := unsigned_strictAntiOn (X := X m) (convex_Ioi (1:ℝ))
    (fun _ hu => pure_euler hm hu) (log_prime hm) (fun _ hu => P_pos hu) j g hg
  have he := ha.antitoneOn (show t ∈ Ioi (1:ℝ) from ht) (ht.trans_le hs) hs
  simp only [show g+j=k by unfold g; omega] at he
  exact (div_le_one (P_pos (ht.trans_le hs) _)).mp
    (he.trans ((div_le_one (P_pos ht _)).mpr hle))

def FiniteTest (M K : ℕ) : Prop :=
  ∀ r m ℓ k : ℕ, r.Prime → m.Prime → r < m →
    (∀ p : ℕ, p.Prime → r < p → m ≤ p) → m < M → ℓ+1 < k → k < K →
    ∃ y : ℝ, 0 < y ∧ U m k 1 y < U m (ℓ+1) 1 y ∧
      U m ℓ 1 (y + Real.log r) < U m (k-1) 1 (y + Real.log r)

/-- For any t > 1, all exponents in [t,∞) share one finite set of tests. -/
theorem finite_test (ht : 1 < t) :
    ∃ M K : ℕ, ∀ s : ℝ, ∀ hs : t ≤ s, ∀ h : ℝ, 0 ≤ h → FiniteTest M K →
      Main s h (ht.trans_le hs) := by
  have hw := Real.summable_nat_rpow.mpr (show -t < -1 by linarith)
  obtain ⟨M,hM⟩ := hw.nat_tsum_vanishing (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have h3 : Nat.Prime 3 := by decide
  have hl := (P_summable (m := 3) ht).tendsto_atTop_zero
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (P_pos (m := 3) ht 1)))
  refine ⟨M,K,fun s hs h hh test => main_of_comparison (ht.trans_le hs) hh ?_⟩
  intro r m ℓ k y hr hm hrm prev hk hy hu
  have mh : m < M := by
    by_contra! hle
    have hsub : rough m 1 ⊆ {n | M ≤ n} := by
      intro n hn
      obtain ⟨p,d,hp,he,hd⟩ := Last.split_rank (j := 0) hn.1
      have eq : n = p := by simpa [Last.one_of_rank hd] using he
      rw [eq]
      exact hle.trans (hn.2 p hp (by rw [eq]))
    have ha := hM (rough m 1) hsub
    rw [← P_subtype m t 1,mem_Iio] at ha
    have hp1 : P m t 1 ≤ P m t 0 := by rw [P_zero]; exact ha.le
    have hb := (pure_strict hm ht).antitone (show 0 ≤ 1 by decide)
    have hp2 : P m t 2 ≤ P m t 1 :=
      (div_le_one (P_pos ht 1)).mp (hb.trans ((div_le_one (P_pos ht _)).mpr hp1))
    have he := pass_exponent ht hs hm (by decide : 1 < 2) hp2
    exact (after_ratio (ht.trans_le hs) hm hy le_rfl he (Nat.succ_pos ℓ) hk).not_ge hu
  have kh : k < K := by
    by_contra! hle
    have hk' := pass_exponent ht hs h3 (show 1 < k by omega) (hK k hle).le
    have hm3 : 3 ≤ m := by have := hr.two_le; omega
    have hd := (div_le_one (P_pos (m := m) (ht.trans_le hs) (ℓ+1))).mp
      ((ratio_block (ht.trans_le hs) hm3 hk.le).trans
        ((div_le_one (P_pos (ht.trans_le hs) _)).mpr
          (no_dip (ht.trans_le hs) (Nat.succ_pos ℓ) hk hk')))
    let g := k-(ℓ+1)
    have eq : g + (ℓ+1) = k := by unfold g; omega
    rw [← eq] at hd hu
    exact (strict_later hm (show 0 < g by omega) (ht.trans_le hs) hy
      (Or.inr (Nat.succ_pos ℓ)) hd).not_ge hu
  obtain ⟨y₀,h0,h1,h2⟩ := test r m ℓ k hr hm hrm prev mh hk kh
  exact lemma_four hr hm hrm hk h0 h1 h2 (ht.le.trans hs) hy hu
end Whole
