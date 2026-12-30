import Endpoint

/-! Crossing of a fixed composite layer with the primes for each exponent above one. -/
noncomputable section
open Real Filter Set Topology
namespace Whole.Seven
open Eight Transport

variable {s h v : ℝ} {j : ℕ}

/-- At a large shift the rescaled mass converges to the pure power mass. -/
theorem large_shift (hs : 1 < s) (j : ℕ) :
    Tendsto (fun h => h * U 2 j s h) atTop (𝓝 (P 2 s j)) := by
  have hp := (raw_sum 2 j hs).summable
  rw [← (raw_sum 2 j hs).tsum_eq]
  simp only [U,mass,← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun h n => h * (rough 2 j).indicator (wt s h) n)
    (g := fun n => raw 2 j n s) hp ?_ ?_
  · intro n
    by_cases hn : n ∈ rough 2 j
    · simp only [raw,indicator_of_mem hn,wt]
      have ht : Tendsto (fun h : ℝ => 1 + log n / h) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
          ((tendsto_const_nhds (x:=log n)).div_atTop (tendsto_id (α:=ℝ)))
      have hd := (tendsto_const_nhds (x:=(n:ℝ)^(-s))).div ht one_ne_zero
      rw [div_one] at hd
      refine hd.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
      have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.1.1)
      change (n:ℝ)^(-s) / (1 + log n / h) = _
      rw [← div_self hh.ne',← add_div,div_div_eq_mul_div,mul_comm, mul_div_assoc]
    · simp only [raw,indicator_of_notMem hn,mul_zero]
      exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh n
    by_cases hn : n ∈ rough 2 j
    · have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.1.1)
      have hn' : 0 ≤ (n:ℝ)^(-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      simp only [raw,indicator_of_mem hn,wt]
      rw [Real.norm_of_nonneg (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hn' hl]
    · simp [raw,hn]

/-- Strict one-way passage also holds from height zero. -/
lemma rise (hs : 1 < s) (hh : 0 ≤ h) (hv : h < v) (hj : 2 ≤ j)
    (hle : U 2 1 s h ≤ U 2 j s h) : U 2 1 s v < U 2 j s v := by
  have he : j-1+1 = j := by omega
  obtain ⟨a,hd⟩ := pure_drop Nat.prime_two (show 0 < j-1 by omega) 1
  have hi := (baseSum 2).integrable_diff (j := 1) Nat.prime_two (j-1) hs.le hh (Or.inr one_pos)
  have hk := (baseSum 2).integrable_diff (j := 1) Nat.prime_two (j-1) hs.le (hh.trans hv.le) (Or.inr one_pos)
  have hl : 0 ≤ lap (diffAt (P 2) (j-1) 1) s h := by
    rw [(baseSum 2).lap_diff Nat.prime_two _ hs.le hh (Or.inr one_pos),he,sub_nonneg]
    exact hle
  have hsa : s < a := lt_of_not_ge (fun e => (hd.negative_after e hi).not_ge hl)
  have hn := hd.increase hs.le hsa hv hi hk hl
  rw [(baseSum 2).lap_diff Nat.prime_two _ hs.le (hh.trans hv.le) (Or.inr one_pos),he,sub_pos] at hn
  exact hn

lemma at_anchor (hs : 1 < s) (hj : 2 ≤ j) :
    U 2 j s Farhi.threshold < U 2 1 s Farhi.threshold := by
  have he := farhi_anchor.prime_wins (time (s-1)) hj
  rw [W,W,eps_time (sub_pos.mpr hs),show 1 + (s-1) = s by ring] at he
  exact he

def Meets (s : ℝ) (j : ℕ) (h : ℝ) := 0 < h ∧ U 2 j s h = U 2 1 s h

theorem one_crossing (hs : 1 < s) (hj : 2 ≤ j) (hp : P 2 s 1 < P 2 s j) :
    ∃! h, Meets s j h := by
  obtain ⟨v,hv,hv'⟩ := ((eventually_gt_atTop Farhi.threshold).and
    ((large_shift hs 1).eventually_lt (large_shift hs j) hp)).exists
  have ha := farhi_anchor.pos
  have hl := lt_of_mul_lt_mul_left hv' (ha.trans hv).le
  let t := time (s-1)
  have hw (k : ℕ) (hk : 1 ≤ k) : ContinuousOn (fun h => U 2 k s h) (Icc Farhi.threshold v) := by
    have hc := W_on t ha v hk
    simpa only [W,t,eps_time (sub_pos.mpr hs),show 1+(s-1)=s by ring] using hc
  have hf := (hw j (by omega)).sub (hw 1 le_rfl)
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc hv.le hf
    ⟨sub_nonpos.mpr (at_anchor hs hj).le,sub_nonneg.mpr hl.le⟩
  have heq : U 2 j s h = U 2 1 s h := sub_eq_zero.mp he
  have hh' := ha.trans_le hh.1
  refine ⟨h,⟨hh',heq⟩,?_⟩
  rintro u ⟨hu,he'⟩
  rcases lt_trichotomy u h with hlt|e|hlt
  · exact ((rise hs hu.le hlt hj he'.ge).ne heq.symm).elim
  · exact e
  · exact ((rise hs hh'.le hlt hj heq.ge).ne he'.symm).elim

end Whole.Seven
