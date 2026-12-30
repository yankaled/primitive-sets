import EtaDefs

/-! Euler's transformation of the alternating zeta series. Complete
monotonicity follows by differentiating each finite difference. Pairing
consecutive terms gives the exact finite expansion with a positive tail. -/
noncomputable section
open Real Set
namespace Whole.Grid
variable {s x : ℝ}

lemma eta_deriv (s : ℝ) (k : ℕ) (hx : 0 < x) :
    HasDerivAt (etaDiff s k) (-s * etaDiff (s+1) k x) x := by
  induction k generalizing x with
  | zero =>
    have he : etaDiff s 0 = fun y => y^(-s) := by ext1; rw [etaDiff]
    rw [he,etaDiff,show -(s+1) = -s-1 by ring]
    exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  | succ k ih =>
    have he : etaDiff s (k+1) = fun y => etaDiff s k y - etaDiff s k (y+1) := by
      ext1; rw [etaDiff]
    rw [he,etaDiff,mul_sub]
    have h := (ih (show 0 < x+1 by linarith)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at h
    exact (ih hx).sub h

theorem etaDiff_nonneg (hs : 0 < s) (k : ℕ) (hx : 0 < x) : 0 ≤ etaDiff s k x := by
  induction k generalizing x s with
  | zero => rw [etaDiff]; positivity
  | succ k ih =>
    have hd : DifferentiableOn ℝ (etaDiff s k) (Ioi 0) :=
      fun y hy => (eta_deriv s k hy).differentiableAt.differentiableWithinAt
    have ha : AntitoneOn (etaDiff s k) (Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hd.continuousOn (hd.mono interior_subset)
      intro y hy
      have hy' : 0 < y := interior_subset hy
      rw [(eta_deriv s k hy').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le)
        (ih (by linarith : 0 < s+1) hy')
    rw [etaDiff,sub_nonneg]
    exact ha hx (show 0 < x+1 by linarith) (by linarith)

lemma etaDiff_le_one (hs : 0 < s) (k : ℕ) : etaDiff s k 1 ≤ 1 := by
  induction k with
  | zero => rw [etaDiff,Real.one_rpow]
  | succ k ih =>
    rw [etaDiff]
    exact (sub_le_self _ (etaDiff_nonneg hs _ (by norm_num))).trans ih

namespace Eta

def row (s : ℝ) (k n : ℕ) := etaDiff s k ((n:ℝ)+1)
def E (s : ℝ) (k : ℕ) := ∑' n : ℕ, row s k (2*n)
def O (s : ℝ) (k : ℕ) := ∑' n : ℕ, row s k (2*n+1)
def A (s : ℝ) (k : ℕ) := E s (k+1)

lemma succ (s : ℝ) (k : ℕ) :
    row s (k+1) = fun n => row s k n - row s k (n+1) := by
  ext n
  simp only [row,etaDiff,Nat.cast_add,Nat.cast_one]

lemma row_sum (hs : 1 < s) (k : ℕ) : Summable (row s k) := by
  induction k with
  | zero =>
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
    simpa only [show row s 0 = fun n : ℕ => ((n:ℝ)+1)^(-s) by ext1; rw [row,etaDiff],
      Nat.cast_add,Nat.cast_one] using h
  | succ k ih =>
    rw [succ]
    exact ih.sub ((summable_nat_add_iff 1).mpr ih)

lemma even_sum (hs : 1 < s) (k : ℕ) : Summable (fun n : ℕ => row s k (2*n)) :=
  (row_sum hs k).comp_injective (i := fun n : ℕ => 2*n) (by intro a b h; dsimp at h; omega)
lemma odd_sum (hs : 1 < s) (k : ℕ) : Summable (fun n : ℕ => row s k (2*n+1)) :=
  (row_sum hs k).comp_injective (i := fun n : ℕ => 2*n+1) (by intro a b h; dsimp at h; omega)

lemma split (hs : 1 < s) (k : ℕ) : E s k + O s k = ∑' n, row s k n :=
  tsum_even_add_odd (f := row s k) (even_sum hs k) (odd_sum hs k)

lemma pair (hs : 1 < s) (k : ℕ) : A s k = E s k - O s k := by
  rw [A,E,succ, (even_sum hs k).tsum_sub (odd_sum hs k)]
  rfl

lemma first (hs : 1 < s) (k : ℕ) : A s k + O s (k+1) = etaDiff s k 1 := by
  rw [A,split hs,succ,(row_sum hs k).tsum_sub ((summable_nat_add_iff 1).mpr (row_sum hs k)),
    (row_sum hs k).tsum_eq_zero_add,add_sub_cancel_right]
  simp [row]

lemma step (hs : 1 < s) (k : ℕ) : 2 * A s k = etaDiff s k 1 + A s (k+1) := by
  have h := first hs k
  rw [pair hs (k+1)]
  unfold A at h ⊢
  linarith

lemma bounds (hs : 1 < s) (k : ℕ) : 0 ≤ A s k ∧ A s k ≤ 1 := by
  have hp := zero_lt_one.trans hs
  have hn (n : ℕ) : 0 ≤ row s (k+1) n := etaDiff_nonneg hp _ (by positivity)
  have ho : 0 ≤ O s (k+1) := tsum_nonneg (fun n => hn (2*n+1))
  exact ⟨tsum_nonneg (fun n => hn (2*n)), by linarith [first hs k,etaDiff_le_one hp k]⟩

lemma expansion (hs : 1 < s) (N : ℕ) :
    A s 0 = etaSum s N + A s N / 2^N := by
  induction N with
  | zero => simp [etaSum]
  | succ n ih =>
    rw [ih,etaSum,etaSum,Finset.sum_range_succ,pow_succ]
    have he := step hs n
    field_simp
    linarith

lemma alternating (hs : 1 < s) :
    A s 0 = (1 - (2:ℝ)^(1-s)) * (∑' n : ℕ, (n:ℝ)^(-s)) := by
  have h := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  have hζ : (∑' n, row s 0 n) = (∑' n : ℕ, (n:ℝ)^(-s)) := by
    rw [h.tsum_eq_zero_add,Nat.cast_zero,Real.zero_rpow (by linarith : -s ≠ 0),zero_add]
    simp only [row,etaDiff,Nat.cast_add,Nat.cast_one]
  have ho : O s 0 = (2:ℝ)^(-s) * ∑' n, row s 0 n := by
    rw [O,← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [row,etaDiff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    rw [show 2*(n:ℝ)+1+1=2*(n+1) by ring,Real.mul_rpow (by norm_num) (by positivity)]
  rw [pair hs,← hζ,sub_eq_add_neg (1:ℝ) s,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  linarith [split hs 0]

end Eta

lemma eta_denom (hs : 1 < s) : 0 < 1 - (2:ℝ)^(1-s) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem eta_bounds (hs : 1 < s) (N : ℕ) :
    etaSum s N / (1 - (2:ℝ)^(1-s)) ≤ (∑' n : ℕ, (n:ℝ)^(-s)) ∧
    (∑' n : ℕ, (n:ℝ)^(-s)) ≤ (etaSum s N + 1/(2:ℝ)^N) / (1 - (2:ℝ)^(1-s)) := by
  rw [div_le_iff₀ (eta_denom hs),le_div_iff₀ (eta_denom hs),
    mul_comm _ (1 - (2:ℝ)^(1-s)),← Eta.alternating hs,Eta.expansion hs]
  obtain ⟨hl,hu⟩ := Eta.bounds hs N
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add_right (div_le_div_of_nonneg_right hu (by positivity)) _⟩

lemma etaSum_pos (hs : 1 < s) {N : ℕ} (hN : 0 < N) : 0 < etaSum s N := by
  apply Finset.sum_pos' (fun k _ => div_nonneg (etaDiff_nonneg (zero_lt_one.trans hs) k
    zero_lt_one) (by positivity))
  exact ⟨0,Finset.mem_range.mpr hN,by norm_num [etaDiff]⟩

theorem eta_log_bounds (hs : 1 < s) {N : ℕ} (hN : 0 < N) :
    log (etaSum s N / (1 - (2:ℝ)^(1-s))) ≤ logZeta s ∧
    logZeta s ≤ log ((etaSum s N + 1/(2:ℝ)^N) / (1 - (2:ℝ)^(1-s))) := by
  have hp := div_pos (etaSum_pos hs hN) (eta_denom hs)
  obtain ⟨ha,hb⟩ := eta_bounds hs N
  exact ⟨Real.log_le_log hp ha,Real.log_le_log (hp.trans_le ha) hb⟩

end Whole.Grid
