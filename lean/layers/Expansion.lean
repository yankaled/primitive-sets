import Layers
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! ## SixZeta -/
section PartSixZeta
/-! The regular part of zeta at one. The unit-cell estimates through zeta
adapt BinaryEstimate in the Farhi project. Here we also bound the constants
numerically for the disk estimates. -/
noncomputable section
open MeasureTheory Set Filter Topology Real Asymptotics
namespace Whole.Small.Six.Zeta
variable {x a t s : ℝ}
abbrev γ := Real.eulerMascheroniConstant

def kernel (t x : ℝ) := x^(-(1+t))
def change (t x : ℝ) := -log x * kernel t x
def rate (a : ℝ) := 5*a^(-(3/2:ℝ))
def rem (a t : ℝ) := ∫ x in a..a+1, kernel t a-kernel t x

theorem dk (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun v => kernel v x) (change t x) t := by
  unfold change kernel
  convert HasDerivAt.const_rpow hx (((hasDerivAt_id' t).const_add 1).neg) using 1
  simp only [Pi.neg_apply]; ring

theorem dx (hx : 0 < x) (t : ℝ) :
    HasDerivAt (change t) (((1+t)*log x-1)*x^(-(1+t)-1)) x := by
  unfold change kernel
  convert ((Real.hasDerivAt_log hx.ne').neg.fun_mul
    (Real.hasDerivAt_rpow_const (p := -(1+t)) (Or.inl hx.ne'))) using 1
  simp only [Pi.neg_apply]; rw [rpow_sub_one hx.ne']; field_simp; ring

theorem dx_bound (ha : 1 ≤ a) (hx : a ≤ x) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖deriv (change t) x‖ ≤ rate a := by
  have hp : 0 < a := by linarith
  have hp' := hp.trans_le hx
  have h1 := ha.trans hx
  have ht0 := ht.1
  have ht1 := ht.2
  have hl := log_nonneg h1
  have he := log_le_rpow_div hp'.le (show (0:ℝ) < 1/2 by norm_num)
  have h2 := Real.one_le_rpow h1 (show (0:ℝ) ≤ 1/2 by norm_num)
  have hu : |(1+t)*log x-1| ≤ 5*x^((1:ℝ)/2) := by
    apply abs_le.mpr
    constructor <;> nlinarith
  rw [(dx hp' t).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (rpow_pos_of_pos hp' _)]
  refine (mul_le_mul hu (rpow_le_rpow_of_exponent_le h1
    (by linarith : -(1+t)-1 ≤ (-2:ℝ))) (by positivity) (by positivity)).trans ?_
  rw [mul_assoc,← rpow_add hp',show (1:ℝ)/2 + -2 = -(3/2:ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp hx (by norm_num)) (by norm_num)

theorem diff_bound (ha : 1 ≤ a) (hx : x ∈ Icc a (a+1)) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖change t a-change t x‖ ≤ rate a := by
  have hp : 0 < a := by linarith
  have h := (convex_Icc a (a+1)).norm_image_sub_le_of_norm_deriv_le
    (f := change t) (fun v hv => (dx (hp.trans_le hv.1) t).differentiableAt)
    (fun _ hv => dx_bound ha hv.1 ht) hx (show a ∈ Icc a (a+1) by simp)
  apply h.trans
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.1)]
  exact mul_le_of_le_one_right (by unfold rate; positivity) (by linarith [hx.2])

theorem integrable (ha : 1 ≤ a) (t : ℝ) :
    IntervalIntegrable (kernel t) volume a (a+1) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith : a ≤ a+1)]
  intro x hx
  have hp : 0 < x := by linarith [hx.1]
  exact (Real.hasDerivAt_rpow_const (p := -(1+t)) (Or.inl hp.ne')).continuousAt.continuousWithinAt

theorem lip (ha : 1 ≤ a) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖rem a t-rem a s‖ ≤ rate a * ‖t-s‖ := by
  have hp : 0 < a := by linarith
  have hi (v : ℝ) : IntervalIntegrable (fun x => kernel v a-kernel v x) volume a (a+1) :=
    (intervalIntegrable_const (c := kernel v a)).sub (integrable ha v)
  rw [rem,rem,← intervalIntegral.integral_sub (hi t) (hi s)]
  have hb (x : ℝ) (hx : x ∈ uIoc a (a+1)) :
      ‖(kernel t a-kernel t x)-(kernel s a-kernel s x)‖ ≤ rate a * ‖t-s‖ := by
    rw [uIoc_of_le (by linarith : a ≤ a+1)] at hx
    have hd (v : ℝ) := (dk hp v).sub (dk (hp.trans hx.1) v)
    apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := fun v => kernel v a-kernel v x) (fun v _ => (hd v).differentiableAt) _ hs ht
    intro v hv
    erw [(hd v).deriv]
    exact diff_bound ha (Ioc_subset_Icc_self hx) hv
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
def part (t : ℝ) := ∑' n : ℕ, rem (n+1) t
def bound := ∑' n : ℕ, rate (n+1)

theorem summable_rate : Summable (fun n : ℕ => rate (n+1)) := by
  have hp := summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)
  simpa [rate] using ((summable_nat_add_iff 1).mpr hp).mul_left 5

theorem at_zero (ha : 1 ≤ a) :
    rem a 0 = 1/a - (log (a+1)-log a) := by
  have hp : 0 < a := by linarith
  rw [rem,intervalIntegral.integral_sub intervalIntegrable_const (integrable ha 0),
    intervalIntegral.integral_const]
  simp only [kernel,add_zero,rpow_neg_one,add_sub_cancel_left,one_smul]
  rw [integral_inv_of_pos hp (by linarith),log_div (by positivity) hp.ne',one_div]

theorem value_zero : HasSum (fun n : ℕ => rem (n+1) 0) γ := by
  have hn (n : ℕ) : 0 ≤ rem (n+1) 0 := by
    rw [at_zero (by simp),sub_nonneg,← log_div (by positivity) (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have hh (N : ℕ) : ∑ n ∈ Finset.range N, rem (n+1) 0 =
      (harmonic N : ℝ) - log ((N:ℝ)+1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih,at_zero (by simp),harmonic_succ]
      push_cast
      ring
  simp_rw [hh]
  exact tendsto_harmonic_sub_log_add_one

theorem summable (ht : t ∈ Icc (0:ℝ) 1) : Summable (fun n : ℕ => rem (n+1) t) := by
  have hd : Summable (fun n : ℕ => rem (n+1) t - rem (n+1) 0) :=
    (summable_rate.mul_right ‖t-0‖).of_norm_bounded
      (fun n => lip (by simp) ht (by simp))
  simpa only [Pi.add_apply,sub_add_cancel] using hd.add value_zero.summable

theorem part_bound (ht : t ∈ Icc (0:ℝ) 1) : |part t - γ| ≤ bound*t := by
  rw [part,← value_zero.tsum_eq,← (summable ht).tsum_sub value_zero.summable,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ((summable ht).sub value_zero.summable).norm).trans ?_
  rw [bound,← tsum_mul_right]
  apply Summable.tsum_le_tsum _ ((summable ht).sub value_zero.summable).norm (summable_rate.mul_right _)
  intro n
  simpa only [Pi.sub_apply,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using
    lip (show 1 ≤ (n:ℝ)+1 by simp) ht (show (0:ℝ) ∈ Icc 0 1 by simp)

theorem positive_formula (ha : 1 ≤ a) (ht : 0 < t) :
    rem a t = kernel t a - (a^(-t)-(a+1)^(-t))/t := by
  have hp : 0 < a := by linarith
  rw [rem,intervalIntegral.integral_sub intervalIntegrable_const (integrable ha t),
    intervalIntegral.integral_const,add_sub_cancel_left,one_smul]
  unfold kernel
  rw [integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le (by linarith)]; simp [hp]⟩),
    show -(1+t)+1 = -t by ring]
  field_simp
  ring
theorem zeta (ht : t ∈ Ioc (0:ℝ) 1) :
    (∑' n : ℕ, (n:ℝ)^(-(1+t))) = 1/t + part t := by
  have hp := ht.1
  let f := fun n : ℕ => (n:ℝ)^(-(1+t))
  have hf0 : f 0 = 0 := by simp only [f,Nat.cast_zero,Real.zero_rpow (by linarith : -(1+t) ≠ 0)]
  have hf : Summable f := summable_nat_rpow.mpr (by linarith)
  let g := fun n : ℕ => ((n:ℝ)+1)^(-t)
  have he (N : ℕ) : ∑ n ∈ Finset.range N, f (n+1) = (1-g N)/t +
      ∑ n ∈ Finset.range N, rem (n+1) t := by
    have hg (n : ℕ) : f (n+1) = (g n-g (n+1))/t + rem (n+1) t := by
      rw [positive_formula (by simp) hp]
      simp only [f,g,kernel,Nat.cast_add,Nat.cast_one]
      ring
    simp_rw [hg,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_range_sub']
    simp [g]
  have ht' : Tendsto g atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hx := ((ht'.const_sub 1).div_const t).add
    ((summable (Ioc_subset_Icc_self ht)).hasSum.tendsto_sum_nat)
  have hh := ((summable_nat_add_iff 1).mpr hf).hasSum.tendsto_sum_nat
  simp_rw [he] at hh
  have ho := tendsto_nhds_unique hh hx
  change ∑' n, f n = _
  rw [hf.tsum_eq_zero_add,hf0,zero_add,ho,sub_zero]
  rfl

theorem rem_le (ha : 1 ≤ a) (ht : t ∈ Ioc (0:ℝ) 1) :
    0 ≤ rem a t ∧ rem a t ≤ kernel t a - kernel t (a+1) := by
  have hp : 0 < a := by linarith
  have hi : IntervalIntegrable (fun x => kernel t a-kernel t x) volume a (a+1) :=
    (intervalIntegrable_const (c := kernel t a)).sub (integrable ha t)
  have hn : -(1+t) ≤ 0 := by linarith [ht.1]
  have h0 : a ≤ a+1 := by linarith
  constructor
  · apply intervalIntegral.integral_nonneg h0
    exact fun _ hx => sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hp hx.1 hn)
  · have hv := intervalIntegral.integral_mono_on h0 hi
      (intervalIntegrable_const (c := kernel t a - kernel t (a+1)))
      (fun z hz => sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (hp.trans_le hz.1) hz.2 hn) _)
    simpa [rem] using hv

lemma part_range (ht : t ∈ Ioc (0:ℝ) 1) : 0 ≤ part t ∧ part t ≤ 1 := by
  refine ⟨tsum_nonneg (fun n => (rem_le (by simp) ht).1), ?_⟩
  apply le_of_tendsto (summable (Ioc_subset_Icc_self ht)).hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun N => ?_
  let u := fun n : ℕ => kernel t ((n:ℝ)+1)
  have h : ∀ i : ℕ, rem (i+1) t ≤ u i - u (i+1) := by
    intro i
    simpa [u] using (rem_le (show (1:ℝ) ≤ i+1 by simp) ht).2
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_range_sub']
  have h₀ : u 0 = 1 := by simp [u,kernel]
  have hp : 0 ≤ u N := by unfold u kernel; positivity
  linarith

theorem pseries_bound : (∑' n : ℕ, (n:ℝ)^(-(3/2:ℝ))) ≤ 3 := by
  have ht : (1/2:ℝ) ∈ Ioc (0:ℝ) 1 := by norm_num
  rw [show -(3/2:ℝ) = -(1+1/2) by norm_num, zeta ht]
  linarith [(part_range ht).2]

theorem bound_le : bound ≤ 15 := by
  have he := Real.summable_nat_rpow.mpr (show -(3/2:ℝ) < -1 by norm_num)
  have hsum := pseries_bound
  rw [he.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0),
    zero_add] at hsum
  unfold bound rate
  rw [tsum_mul_left]
  push_cast at hsum
  linarith

def Z (t : ℝ) := 1+t*part t

theorem rangeZ (ht : t ∈ Ioc (0:ℝ) 1) : 1 ≤ Z t ∧ Z t ≤ 1+t := by
  obtain ⟨h₁,h₂⟩ := part_range ht
  unfold Z
  exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1.le h₁), by nlinarith [ht.1]⟩

theorem log_bounds (ht : t ∈ Ioc (0:ℝ) 1) :
    0 ≤ log (Z t) ∧ log (Z t) ≤ t ∧ |log (Z t) - γ*t| ≤ 16*t^2 := by
  obtain ⟨h1,h2⟩ := rangeZ ht
  have hp : 0 < Z t := by linarith
  have hu := log_le_sub_one_of_pos hp
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have he : 1/Z t ≤ 1-Z t+1+(Z t-1)^2 := by
    rw [div_le_iff₀ hp]
    linarith only [show 0 ≤ (Z t-1)^3 from pow_nonneg (by linarith) _]
  rw [one_div] at he
  have hv := (part_bound (Ioc_subset_Icc_self ht)).trans
    (mul_le_mul_of_nonneg_right bound_le ht.1.le)
  have hζ : Z t = 1+t*part t := rfl
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 ht.1.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 ht.1.le
  have hsq : (Z t-1)^2 ≤ t^2 := by nlinarith
  exact ⟨Real.log_nonneg h1, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem log_pos_axis (ht : t ∈ Ioc (0:ℝ) 1) :
    Z t = t * ∑' n : ℕ, (n:ℝ)^(-(1+t)) := by
  rw [zeta ht,Z,mul_add,mul_one_div_cancel ht.1.ne']

end Whole.Small.Six.Zeta
end
end PartSixZeta

/-! ## SixCauchy -/
section PartSixCauchy
/-! Cauchy transfer on the disk of radius 14/5. The local arguments for
uniqueness and domination adapt CauchyTransfer and AuxiliarySector in
the Farhi project. The disk and quantitative coefficient bound are new. -/

noncomputable section
open MeasureTheory Set Filter Topology Real Metric
open scoped NNReal
namespace Whole.Small.Six

def R : ℝ := 14/5
abbrev D := ball (0:ℂ) R
abbrev K := closedBall (0:ℂ) R
theorem R_pos : 0 < R := by norm_num [R]
theorem R_gt : 2 < R := by norm_num [R]
theorem D_sub : D ⊆ K := ball_subset_closedBall
lemma memK {z : ℂ} : z ∈ K ↔ ‖z‖ ≤ R := by simp [K, mem_closedBall]
lemma memD {z : ℂ} : z ∈ D ↔ ‖z‖ < R := by simp [D, mem_ball]

def expansion (F : ℂ → ℂ) (u : ℕ → ℂ) := ∀ x ∈ Ioo (0:ℝ) 1,
    HasSum (fun n => u n*(x:ℂ)^n) (F x)

theorem first {f : ℕ → ℂ} {F : ℂ → ℂ} (h : expansion F f) (hf : ContinuousAt F 0) :
    f 0 = F 0 := by
  have hs := (h (1/2) (by norm_num)).summable
  obtain ⟨C,hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  let g := fun x : ℝ => ∑' n, f n*(x:ℂ)^n
  have hg : ContinuousOn g (Icc 0 (1/4)) := by
    have hi : Summable (fun n : ℕ => C*((1:ℝ)/2)^n) :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
    apply continuousOn_tsum (f := fun n (x : ℝ) => f n*(x:ℂ)^n) _ hi
    · intro n x hx
      have hb : ‖f n*((↑((1:ℝ)/2)):ℂ)^n‖ ≤ C := hC (mem_range_self n)
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hb
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
      apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ((1:ℝ)/2)^n))
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 (by linarith [hx.2]) n) (norm_nonneg _)
    · intro n; fun_prop
  have hv : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) := by
    apply (hg 0 (by norm_num)).mono_of_mem_nhdsWithin
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1/4,by norm_num,Ioo_subset_Icc_self⟩
  have he : g =ᶠ[𝓝[>] 0] fun x => F (x:ℂ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hy
    exact (h _ ⟨hx,hy⟩).tsum_eq
  have ht : Tendsto (fun x : ℝ => F (x:ℂ)) (𝓝[>] 0) (𝓝 (F 0)) := by
    apply hf.tendsto.comp
    exact_mod_cast (show Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 (0:ℂ)) by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto)
  have h0 := tendsto_nhds_unique hv (ht.congr' he.symm)
  have hh : g 0 = f 0 := by
    unfold g
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp
  exact hh.symm.trans h0

lemma expansion_tail {f : ℕ → ℂ} {F : ℂ → ℂ} (h : expansion F f)
    (hf : ContinuousAt F 0) : expansion (dslope F 0) (fun n => f (n+1)) := by
  intro x hx
  have hi := (hasSum_nat_add_iff' 1).mpr (h x hx)
  have hv : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hh := hi.mul_right (x:ℂ)⁻¹
  simp only [Finset.sum_range_one,first h hf,pow_zero,mul_one] at hh
  rw [dslope_of_ne _ hv,slope_def_field,sub_zero,div_eq_mul_inv]
  apply hh.congr_fun
  intro n
  rw [pow_succ]
  field_simp

lemma unique_coeff {a b : ℕ → ℂ} {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F D)
    (ha : expansion F a) (hb : expansion F b) (n : ℕ) : a n = b n := by
  have hn := ball_mem_nhds (0:ℂ) R_pos
  induction n generalizing F a b with
  | zero =>
    have hc := (hd.differentiableAt hn).continuousAt
    exact (first ha hc).trans (first hb hc).symm
  | succ n ih =>
    have hc := (hd.differentiableAt hn).continuousAt
    exact ih ((Complex.differentiableOn_dslope hn).mpr hd)
      (expansion_tail ha hc) (expansion_tail hb hc)

def C (F : ℂ → ℂ) (j : ℕ) := cauchyPowerSeries F 0 R j (fun _ => 1)

lemma cauchy_expansion {F : ℂ → ℂ} (hf : DiffContOnCl ℂ F D) :
    expansion F (C F) := by
  let r : ℝ≥0 := ⟨R,R_pos.le⟩
  have hp := hf.hasFPowerSeriesOnBall (R := r) (show 0 < r from R_pos)
  intro x hx
  have hm : (x:ℂ) ∈ eball (0:ℂ) (r:ENNReal) := by
    rw [Metric.eball_coe,mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le]
    exact hx.2.trans (one_lt_two.trans R_gt)
  have hi := hp.hasSum_sub hm
  rw [sub_zero] at hi
  apply hi.congr_fun
  intro n
  have he := (cauchyPowerSeries F 0 R n).map_smul_univ (fun _ => (x:ℂ)) (fun _ => (1:ℂ))
  simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  exact (mul_comm _ _).trans he.symm

lemma cauchy_bound {F : ℂ → ℂ} {B : ℝ} (hB : ∀ z ∈ sphere (0:ℂ) R, ‖F z‖ ≤ B)
    (j : ℕ) : ‖C F j‖ ≤ B * (5/14)^j := by
  rw [C,cauchyPowerSeries_apply]
  have he : R * ((5/14)^j * (R⁻¹ * B)) = B * (5/14)^j := by
    unfold R
    ring
  rw [← he]
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const R_pos.le
  intro z hz
  simp only [norm_smul,norm_pow,norm_div,norm_one,norm_inv,mem_sphere_iff_norm.mp hz]
  rw [show (1:ℝ)/R=5/14 by norm_num [R]]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB z hz)
    (inv_nonneg.mpr R_pos.le)) (by positivity)

theorem transfer {F : ℂ → ℂ} {a : ℕ → ℝ} (hf : DiffContOnCl ℂ F D)
    (h : expansion F (fun j => (a j:ℂ)))
    (hB : ∀ z ∈ sphere (0:ℂ) R, ‖F z‖ ≤ 10^13) (j : ℕ) :
    |a j| ≤ err j := by
  have h' := cauchy_bound hB j
  rw [unique_coeff hf.differentiableOn (cauchy_expansion hf) h j, Complex.norm_real,
    Real.norm_eq_abs] at h'
  exact h'

theorem under {U : Set ℂ} {S : Set ℝ} (hU : IsOpen U) (hS : MeasurableSet S)
    (f : ℂ → ℝ → ℂ) (hc : ∀ z ∈ U, ContinuousOn (f z) S)
    (hd : ∀ t ∈ S, DifferentiableOn ℂ (fun z => f z t) U)
    (hb : ∀ z ∈ U, ∃ (ε : ℝ) (g : ℝ → ℝ), 0 < ε ∧ closedBall z ε ⊆ U ∧ IntegrableOn g S ∧
      ∀ w ∈ closedBall z ε, ∀ t ∈ S, ‖f w t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => ∫ t in S, f z t) U ∧ ∀ z ∈ U, IntegrableOn (f z) S := by
  classical
  have hi (z) (hz : z ∈ U) : IntegrableOn (f z) S := by
    obtain ⟨ε,g,hε,_,hg,he⟩ := hb z hz
    refine hg.mono' ((hc z hz).aestronglyMeasurable hS) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    exact he z (mem_closedBall_self hε.le) t ht
  refine ⟨?_,hi⟩
  intro z hz
  obtain ⟨ε,g,hε,hs,hg,he⟩ := hb z hz
  have hp : 0 < ε/2 := by positivity
  let d := fun w t => deriv (fun v => f v t) w
  have hm : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (f w) (volume.restrict S) :=
    (eventually_mem_nhds_iff.mpr (hU.mem_nhds hz)).mono fun w hw => (hi w (mem_of_mem_nhds hw)).aestronglyMeasurable
  have ha : AEStronglyMeasurable (d z) (volume.restrict S) := by
    let F := fun w t => if w ∈ U then slope (fun v => f v t) z w else 0
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := F)
    · intro w
      apply ContinuousOn.aestronglyMeasurable _ hS
      unfold F
      by_cases hw : w ∈ U
      · simp only [if_pos hw,slope_def_field]
        exact ((hc w hw).sub (hc z hz)).div_const _
      · simp only [if_neg hw]; exact continuousOn_const
    · filter_upwards [ae_restrict_mem hS] with t ht
      apply (hasDerivAt_iff_tendsto_slope.mp
        ((hd t ht).differentiableAt (hU.mem_nhds hz)).hasDerivAt).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw
      exact (if_pos (show w ∈ U from hw)).symm
  have hbound : ∀ᵐ t ∂volume.restrict S, ∀ w ∈ ball z (ε/2), ‖d w t‖ ≤ g t/(ε/2) := by
    filter_upwards [ae_restrict_mem hS] with t ht w hw
    have hv : closedBall w (ε/2) ⊆ closedBall z ε := by
      intro v h
      rw [mem_closedBall] at h ⊢
      rw [mem_ball] at hw
      linarith [dist_triangle v w z]
    rw [show d w t = deriv (fun v => f v t) w by rfl,
      ← Complex.cderiv_eq_deriv hU (hd t ht) hp (hv.trans hs)]
    apply Complex.norm_cderiv_le hp
    exact fun v h => he v (hv (le_of_eq h)) t ht
  have hdiff : ∀ᵐ t ∂volume.restrict S, ∀ w ∈ ball z (ε/2),
      HasDerivAt (fun v => f v t) (d w t) w := by
    filter_upwards [ae_restrict_mem hS] with t ht w hw
    have hw' : w ∈ closedBall z ε := ball_subset_closedBall (ball_subset_ball (by linarith) hw)
    exact ((hd t ht).differentiableAt (hU.mem_nhds (hs hw'))).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hp) hm
    (hi z hz) ha hbound (hg.div_const _) hdiff).2.differentiableAt.differentiableWithinAt

lemma integrate_disk {S : Set ℝ} (hS : MeasurableSet S)
    (f : ℂ → ℝ → ℂ) {g : ℝ → ℝ} (hg : IntegrableOn g S)
    (hc : ∀ z ∈ K, ContinuousOn (f z) S)
    (hd : ∀ t ∈ S, DifferentiableOn ℂ (fun z => f z t) K)
    (hb : ∀ z ∈ K, ∀ t ∈ S, ‖f z t‖ ≤ g t) :
    DiffContOnCl ℂ (fun z => ∫ t in S, f z t) D ∧
    ∀ z ∈ K, IntegrableOn (f z) S ∧ ‖∫ t in S, f z t‖ ≤ ∫ t in S, g t := by
  have hbound (z : ℂ) (hz : z ∈ K) : ∀ᵐ t ∂volume.restrict S, ‖f z t‖ ≤ g t :=
    ae_restrict_of_forall_mem hS (hb z hz)
  have hmeas (z : ℂ) (hz : z ∈ K) : AEStronglyMeasurable (f z) (volume.restrict S) := (hc z hz).aestronglyMeasurable hS
  refine ⟨⟨?_,?_⟩,fun z hz => ⟨hg.mono' (hmeas z hz) (hbound z hz),
    norm_integral_le_of_norm_le hg (hbound z hz)⟩⟩
  · apply (under (U := D) isOpen_ball hS f (fun z hz => hc z (D_sub hz))
      (fun t ht => (hd t ht).mono D_sub) ?_).1
    intro z hz
    obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz)
    exact ⟨ε,g,hε,hsub,hg,fun w hw => hb w (D_sub (hsub hw))⟩
  · refine (continuousOn_of_dominated hmeas hbound hg ?_).mono closure_ball_subset_closedBall
    exact ae_restrict_of_forall_mem hS (fun t ht => (hd t ht).continuousOn)

end Whole.Small.Six
end
end PartSixCauchy

/-! ## SixContinuation -/
section PartSixContinuation
/-! Subtract the constant and linear terms in the Mellin integral on (0,1].
The two quotients with removable singularities are divided differences. -/

noncomputable section
open MeasureTheory Set Filter Topology Real Metric
namespace Whole.Small.Six

def lead (z : ℂ) (t : ℝ) : ℂ := Complex.exp (-z * (Real.log t:ℂ))
def rem (G : ℂ → ℝ → ℂ) (W : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  lead z t * (G z t - G z 0 - (t:ℂ)*W z)
def major (t : ℝ) := (10:ℝ)^12 * t ^ (2-R)
def big (t : ℝ) := (10:ℝ)^6 * Real.exp (-(1/2)*t)

def continued (G : ℂ → ℝ → ℂ) (W : ℂ → ℂ) (Q : ℂ → ℝ → ℂ) (z : ℂ) : ℂ :=
  (∫ t in Ioc (0:ℝ) 1, rem G W z t) + (∫ t in Ioi (1:ℝ), Q z t) -
    dslope (fun w => G w 0) 1 z - dslope W 2 z

/-- Local analytic hypotheses on the Euler product before integration.
G includes the factor exp(-ht), W is its t derivative at zero, and Q is
the unregularized product times exp(-ht) on t > 1. -/
structure Bounds (G : ℂ → ℝ → ℂ) (W : ℂ → ℂ) (Q : ℂ → ℝ → ℂ) : Prop where
  gc : ∀ z ∈ K, ContinuousOn (G z) (Ioc 0 1)
  qc : ∀ z ∈ K, ContinuousOn (Q z) (Ioi 1)
  gd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun z => G z t) K
  qd : ∀ t ∈ Ioi (1:ℝ), DifferentiableOn ℂ (fun z => Q z t) K
  wd : DifferentiableOn ℂ W K
  g0 : ∀ z ∈ K, ‖G z 0‖ ≤ 10^8
  w0 : ∀ z ∈ K, ‖W z‖ ≤ 10^10
  qbound : ∀ z ∈ K, ∀ t ∈ Ioi (1:ℝ), ‖Q z t‖ ≤ big t
  taylor : ∀ z ∈ K, ∀ t ∈ Ioc (0:ℝ) 1,
    ‖G z t - G z 0 - (t:ℂ) * W z‖ ≤ 10^12 * t^2

variable {G Q : ℂ → ℝ → ℂ} {W : ℂ → ℂ}

lemma monomial {a : ℝ} (ha : -1 < a) :
    IntegrableOn (fun t => t^a) (Ioc (0:ℝ) 1) ∧
    (∫ t in Ioc (0:ℝ) 1, t^a) = 1/(a+1) := by
  have h : IntervalIntegrable (fun t : ℝ => t^a) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' ha
  refine ⟨h.1,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl ha),
    Real.one_rpow, Real.zero_rpow (by linarith : a+1 ≠ 0),sub_zero]

lemma major_int : IntegrableOn major (Ioc 0 1) ∧
    (∫ t in Ioc (0:ℝ) 1, major t) = 5*10^12 := by
  obtain ⟨hi,he⟩ := monomial (show -1 < 2-R by norm_num [R])
  refine ⟨hi.const_mul _,?_⟩
  unfold major
  rw [integral_const_mul,he]
  norm_num [R]

lemma big_int : IntegrableOn big (Ioi 1) ∧
    (∫ t in Ioi (1:ℝ), big t) ≤ 2*10^6 := by
  have hn : -(1/2:ℝ) < 0 := by norm_num
  refine ⟨(integrableOn_exp_mul_Ioi hn 1).const_mul _,?_⟩
  unfold big
  rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_one]
  linarith [Real.exp_le_one_iff.mpr hn.le]

lemma Bounds.rem_bound (H : Bounds G W Q) (z : ℂ) (hz : z ∈ K)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : ‖rem G W z t‖ ≤ major t := by
  have hle : ‖lead z t‖ = t ^ (-z.re) := by
    rw [lead,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.neg_re,Real.rpow_def_of_pos ht.1,mul_comm]
  have hl : ‖lead z t‖ ≤ t ^ (-R) := by
    rw [hle]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (neg_le_neg
      ((Complex.re_le_norm z).trans (memK.mp hz)))
  rw [rem,norm_mul]
  refine (mul_le_mul hl (H.taylor z hz t ht) (norm_nonneg _) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
  unfold major
  rw [sub_eq_neg_add, Real.rpow_add ht.1,Real.rpow_two]
  ring

lemma Bounds.small_int (H : Bounds G W Q) :
    DiffContOnCl ℂ (fun z => ∫ t in Ioc (0:ℝ) 1, rem G W z t) D ∧
    ∀ z ∈ K, IntegrableOn (rem G W z) (Ioc 0 1) ∧
      ‖∫ t in Ioc (0:ℝ) 1, rem G W z t‖ ≤ 5*10^12 := by
  rw [← major_int.2]
  refine integrate_disk measurableSet_Ioc _ major_int.1 ?_ ?_ H.rem_bound
  · intro z hz t ht
    have hg := H.gc z hz t ht
    have ht0 := ht.1.ne'
    have hlead : ContinuousAt (lead z) t := by unfold lead; fun_prop (disch := exact ht0)
    have hw : ContinuousAt (fun u : ℝ => (u:ℂ)*W z) t := by fun_prop
    exact hlead.continuousWithinAt.mul ((hg.sub continuousWithinAt_const).sub hw.continuousWithinAt)
  · intro t ht
    have hg := H.gd t ⟨ht.1.le,ht.2⟩
    have h0 := H.gd 0 (by simp)
    have hw := H.wd
    unfold rem lead
    fun_prop

lemma dslope_bound {A : ℂ → ℂ} {c z : ℂ} {B : ℝ} (hc : c ∈ D)
    (hδ : ‖c‖ ≤ 2) (hz : z ∈ sphere (0:ℂ) R)
    (hb : ∀ w ∈ K, ‖A w‖ ≤ B) : ‖dslope A c z‖ ≤ 3*B := by
  have hn := mem_sphere_iff_norm.mp hz
  rw [sub_zero] at hn
  have hdist : 4/5 ≤ ‖z-c‖ := by
    unfold R at hn
    linarith [norm_sub_norm_le z c]
  have hne : z ≠ c := fun e => by rw [e] at hn; linarith [R_gt]
  have hB := hb c (D_sub hc)
  have hp := (norm_nonneg _).trans hB
  rw [dslope_of_ne _ hne, slope_def_field, norm_div, div_le_iff₀ (by linarith : 0 < ‖z-c‖)]
  refine (norm_sub_le _ _).trans ?_
  have hx := hb z (memK.mpr hn.le)
  nlinarith

lemma one_mem : (1:ℂ) ∈ D := memD.mpr (by norm_num [R])
lemma two_mem : (2:ℂ) ∈ D := memD.mpr (by norm_num [R])

lemma Bounds.continued_diff (H : Bounds G W Q) : DiffContOnCl ℂ (continued G W Q) D := by
  have hd := (integrate_disk measurableSet_Ioi Q big_int.1 H.qc H.qd H.qbound).1
  have hd1 := (Complex.differentiableOn_dslope (show K ∈ 𝓝 (1:ℂ) from
    mem_of_superset (isOpen_ball.mem_nhds one_mem) D_sub)).mpr (H.gd 0 (by simp))
  have hd2 := (Complex.differentiableOn_dslope (show K ∈ 𝓝 (2:ℂ) from
    mem_of_superset (isOpen_ball.mem_nhds two_mem) D_sub)).mpr H.wd
  exact (((H.small_int.1.add hd).sub (hd1.mono closure_ball_subset_closedBall).diffContOnCl).sub
    (hd2.mono closure_ball_subset_closedBall).diffContOnCl)

lemma Bounds.continued_bound (H : Bounds G W Q) (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) :
    ‖continued G W Q z‖ ≤ 10^13 := by
  have hk : z ∈ K := sphere_subset_closedBall hz
  have hq := ((integrate_disk measurableSet_Ioi Q big_int.1 H.qc H.qd H.qbound).2 z hk).2
  have hg := (H.small_int.2 z hk).2
  have ha := dslope_bound one_mem (by norm_num) hz (A := fun w => G w 0) H.g0
  have hb := dslope_bound two_mem (by norm_num) hz H.w0
  unfold continued
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) hb).trans ?_
  refine (add_le_add_left (add_le_add (norm_add_le _ _) ha) _).trans ?_
  linarith [big_int.2]

end Whole.Small.Six
end
end PartSixContinuation

/-! ## SixIdentification -/
section PartSixIdentification
/-! Identification of the positive-axis coefficients of the continued function
with the actual weights U. All integrals and all series are over full ranges. -/

noncomputable section
open MeasureTheory Set Filter Topology Real Metric
namespace Whole.Small.Six

def term (m : ℕ) (h x : ℝ) (j : ℕ) (t : ℝ) :=
  Transport.kernel (fun u => P m u j) 1 h t * x^j
def total (m : ℕ) (h x t : ℝ) := ∑' j, term m h x j t

structure Agrees (m : ℕ) (h : ℝ) (G Q : ℂ → ℝ → ℂ) : Prop where
  small : ∀ x ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1,
    (total m h x t:ℂ) = lead x t * G x t
  large : ∀ x ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioi (1:ℝ), (total m h x t:ℂ) = Q x t

variable {m : ℕ} {h x : ℝ} {G Q : ℂ → ℝ → ℂ} {W : ℂ → ℂ}

lemma term_sum (m : ℕ) (h : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : 0 < t) :
    Summable (fun j => term m h x j t) := by
  have h1 : 1 < 1+t := by linarith
  refine Summable.of_nonneg_of_le ?_ ?_
    ((P_summable (m := m) h1).mul_left (Real.exp (-h*t)))
  · intro j
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (P_pos h1 _).le) (pow_nonneg hx.1.le _)
  · intro j
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (P_pos h1 _).le)
      (pow_le_one₀ hx.1.le hx.2.le)

lemma mass_series (hm : m.Prime) (hh : 0 < h) (hx : x ∈ Ioo (0:ℝ) 1)
    (hi : IntegrableOn (total m h x) (Ioi 0)) :
    HasSum (fun j => U m j 1 h * x^j) (∫ t in Ioi (0:ℝ), total m h x t) := by
  have hc (j : ℕ) := (baseSum m).converges j le_rfl hh.le
  have ht : HasSum (fun j => ∫ t in Ioi (0:ℝ), term m h x j t)
      (∫ t in Ioi (0:ℝ), total m h x t) := by
    apply hasSum_integral_of_dominated_convergence (term m h x)
    · intro j
      exact ((Transport.rough_kernel_int hm hh.le (Or.inl hh) (hc j)).mul_const
        (x^j)).aestronglyMeasurable
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h1 : 1 < 1+t := lt_add_of_pos_right _ ht
      exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (P_pos h1 _).le) (pow_nonneg hx.1.le _))).le
    · exact ae_restrict_of_forall_mem measurableSet_Ioi (term_sum m h hx)
    · exact hi
    · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (term_sum m h hx t ht).hasSum)
  refine ht.congr_fun ?_
  intro j
  unfold term
  rw [integral_mul_const]
  exact congrArg (fun u => u * x^j) (Transport.rough_kernel_lap hh.le (Or.inl hh) (hc j)).symm

lemma axis_mem (hx : x ∈ Ioo (0:ℝ) 1) : (x:ℂ) ∈ K := by
  rw [memK, Complex.norm_of_nonneg hx.1.le]
  exact hx.2.le.trans (one_lt_two.trans R_gt).le

lemma monomialC {a : ℝ} (ha : -1 < a) (c : ℂ) :
    IntegrableOn (fun t => (↑(t^a:ℝ):ℂ)*c) (Ioc (0:ℝ) 1) ∧
    (∫ t in Ioc (0:ℝ) 1, (↑(t^a:ℝ):ℂ)*c) = c/((a:ℂ)+1) := by
  obtain ⟨hi,he⟩ := monomial ha
  refine ⟨hi.ofReal.mul_const _,?_⟩
  refine (integral_mul_const (μ := volume.restrict (Ioc (0:ℝ) 1)) c (fun t : ℝ => (↑(t^a:ℝ):ℂ))).trans ?_
  refine (congrArg (fun z : ℂ => z*c) (integral_complex_ofReal
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := fun t : ℝ => t^a))).trans ?_
  dsimp only
  rw [he]
  push_cast
  ring

def pole0 (G : ℂ → ℝ → ℂ) (x t : ℝ) : ℂ := ↑(t^(-x):ℝ) * G x 0
def pole1 (W : ℂ → ℂ) (x t : ℝ) : ℂ := ↑(t^(1-x):ℝ) * W x

lemma axis_split (H : Agrees m h G Q) (W : ℂ → ℂ) (hx : x ∈ Ioo (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    (total m h x t:ℂ) = rem G W x t + pole0 G x t + pole1 W x t := by
  have he : lead x t = (↑(t^(-x):ℝ):ℂ) := by
    rw [lead,Real.rpow_def_of_pos ht.1,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_neg,mul_comm]
  have he' : t^(1-x) = t*t^(-x) := by
    rw [sub_eq_add_neg,Real.rpow_add ht.1, Real.rpow_one]
  rw [H.small x hx t ht,rem,pole0,pole1,he,he',Complex.ofReal_mul]
  ring

lemma axis_integral (H : Agrees m h G Q) (HB : Bounds G W Q)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (total m h x) (Ioi 0) ∧
    continued G W Q x =
      (↑(∫ t in Ioi (0:ℝ), total m h x t):ℂ) -
        (G 1 0 / (1-x) + W 2 / (2-x)) := by
  let J := fun t => (total m h x t:ℂ)
  have h₀ : IntegrableOn (pole0 G x) (Ioc 0 1) ∧
      (∫ t in Ioc (0:ℝ) 1, pole0 G x t) = G x 0 / (1-x) := by
    have he := monomialC (a := -x) (by linarith [hx.2]) (G x 0)
    rw [Complex.ofReal_neg,neg_add_eq_sub] at he
    exact he
  have h₁ : IntegrableOn (pole1 W x) (Ioc 0 1) ∧
      (∫ t in Ioc (0:ℝ) 1, pole1 W x t) = W x / (2-x) := by
    have he := monomialC (a := 1-x) (by linarith [hx.2]) (W x)
    rw [Complex.ofReal_sub, Complex.ofReal_one,
      show (1:ℂ)-x+1 = 2-x by ring] at he
    exact he
  have hk := (HB.small_int.2 x (axis_mem hx)).1
  have hq := ((integrate_disk measurableSet_Ioi Q big_int.1 HB.qc HB.qd HB.qbound).2
    x (axis_mem hx)).1
  have he : EqOn J (fun t => rem G W x t + pole0 G x t + pole1 W x t) (Ioc 0 1) :=
    axis_split H W hx
  have hi : IntegrableOn J (Ioc 0 1) :=
    ((hk.add h₀.1).add h₁.1).congr_fun he.symm measurableSet_Ioc
  have he' : EqOn J (Q x) (Ioi 1) := H.large x hx
  have hi' : IntegrableOn J (Ioi 1) := hq.congr_fun he'.symm measurableSet_Ioi
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr (fun _ hu hv => (not_lt.mpr hu.2) hv)
  constructor
  · have ht := hi.union hi'
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at ht
    exact ht.re
  · have hn₁ : (x:ℂ) ≠ 1 := by exact_mod_cast hx.2.ne
    have hn₂ : (x:ℂ) ≠ 2 := by exact_mod_cast (hx.2.trans one_lt_two).ne
    rw [← integral_complex_ofReal]
    change _ = (∫ t in Ioi (0:ℝ), J t) - _
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),
      setIntegral_union hd measurableSet_Ioi hi hi',
      setIntegral_congr_fun measurableSet_Ioc he, setIntegral_congr_fun measurableSet_Ioi he',
      integral_add (f := fun t => rem G W x t + pole0 G x t) (hk.add h₀.1) h₁.1,
      integral_add hk h₀.1, h₀.2,h₁.2]
    rw [continued, dslope_of_ne _ hn₁, dslope_of_ne _ hn₂, slope_def_field, slope_def_field,
      ← neg_sub (x:ℂ) 1, ← neg_sub (x:ℂ) 2, div_neg,div_neg,div_neg,div_neg]
    ring

lemma poles_series (A B X h : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n => (A + decay n * B * (X-h))*x^n)
      (A/(1-x) + B*(X-h)/(2-x)) := by
  have h1 := hasSum_geometric_of_lt_one hx.1.le hx.2
  have h2 := hasSum_geometric_of_lt_one (show 0 ≤ x/2 by linarith [hx.1])
    (show x/2 < 1 by linarith [hx.2])
  have he : B*(X-h)/(2-x) = (B*(X-h)/2)*(1-x/2)⁻¹ := by
    rw [show 1-x/2 = (2-x)/2 by ring,div_mul_eq_mul_div, inv_div]
    ring
  rw [he, div_eq_mul_inv A]
  apply ((h1.mul_left _).add (h2.mul_left _)).congr_fun
  intro n
  rw [decay,pow_succ, show x/2 = (1/2)*x by ring, mul_pow]
  ring

theorem Bounds.error (HB : Bounds G W Q) (hm : m.Prime) (hh : 0 < h)
    (H : Agrees m h G Q) {A B X : ℝ} (hA : G 1 0 = (A:ℂ))
    (hW : W 2 = (↑(B*(X-h)):ℂ)) (j : ℕ) :
    |U m j 1 h - (A + decay j * B * (X-h))| ≤ err j := by
  refine transfer (a := fun n => U m n 1 h - (A + decay n * B * (X-h)))
    HB.continued_diff ?_ HB.continued_bound j
  intro x hx
  obtain ⟨hi,he⟩ := axis_integral H HB hx
  have hs := Complex.hasSum_ofReal.mpr ((mass_series hm hh hx hi).sub
    (poles_series A B X h hx))
  rw [he,hA,hW]
  push_cast at hs ⊢
  apply hs.congr_fun
  intro n
  ring

end Whole.Small.Six
end
end PartSixIdentification

/-! ## SixEuler -/
section PartSixEuler
/-! The Euler product on the positive real axis, directly from the rough
integer sums. Removing a prime telescopes the logarithm of the product. -/

noncomputable section
open Set Filter Topology Real
namespace Whole.Small.Six

def supported (m : ℕ) : Set ℕ := {n | n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → m ≤ p}
def y (p : ℕ) (t : ℝ) := (p:ℝ)^(-(1+t))
def weighted (m : ℕ) (x t : ℝ) (n : ℕ) :=
  (supported m).indicator (fun k => y k t * x^(rank k)) n
def S (m : ℕ) (x t : ℝ) := ∑' n, weighted m x t n
def atom (p : ℕ) (x t : ℝ) := if p.Prime then -log (1-x*y p t) else 0
def logAtom (m p : ℕ) (x t : ℝ) := if m ≤ p then atom p x t else 0

variable {m : ℕ} {t x : ℝ}

lemma weighted_bound (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (t : ℝ) (n : ℕ) :
    0 ≤ weighted m x t n ∧ weighted m x t n ≤ y n t := by
  have h := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+t))
  by_cases hn : n ∈ supported m
  · rw [weighted,indicator_of_mem hn]
    exact ⟨mul_nonneg h (pow_nonneg hx.1 _), mul_le_of_le_one_right h (pow_le_one₀ hx.1 hx.2)⟩
  rw [weighted,indicator_of_notMem hn]
  exact ⟨le_rfl,h⟩

lemma y_sum (ht : 0 < t) : Summable (fun n => y n t) :=
  Real.summable_nat_rpow.mpr (by linarith)

lemma S_pos (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) : 0 < S m x t := by
  have hw := weighted_bound m hx t
  refine (Summable.of_nonneg_of_le (fun n => (hw n).1) (fun n => (hw n).2)
    (y_sum ht)).tsum_pos (fun n => (hw n).1) 1 ?_
  have hmem : 1 ∈ supported m := ⟨one_ne_zero, fun p hp hd => (hp.not_dvd_one hd).elim⟩
  simp [weighted,hmem,rank,y]

lemma S_series (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    HasSum (fun k => P m (1+t) k * x^k) (S m x t) := by
  have hw := weighted_bound m hx t
  have hh := Summable.of_nonneg_of_le (fun n => (hw n).1) (fun n => (hw n).2) (y_sum ht)
  apply (hh.hasSum.tsum_fiberwise rank).congr_fun
  intro j
  rw [P,mass,← tsum_mul_right,tsum_subtype]
  apply tsum_congr
  intro n
  by_cases hn : rank n = j
  · have he : n ∈ rough m j ↔ n ∈ supported m := by simp [rough,layer,supported,hn]
    by_cases h : n ∈ supported m
    · simp [weighted,h,hn,he,y]
    · simp [weighted,h,hn,he]
  · have he : n ∉ rough m j := fun h => hn h.1.2
    simp [he,hn]

lemma S_two (ht : 0 < t) : S 2 1 t = ∑' n : ℕ, (n:ℝ)^(-(1+t)) := by
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,Real.zero_rpow (by linarith : -(1+t) ≠ 0)]
    simp [weighted,supported]
  have hmem : n ∈ supported 2 := ⟨hn, fun _ hp _ => hp.two_le⟩
  simp [weighted,hmem,y]

lemma S_limit (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    Tendsto (fun m => S m x t) atTop (𝓝 1) := by
  let f := fun n : ℕ => if n = 1 then (1:ℝ) else 0
  have he : ∑' n, f n = 1 := by simp [f]
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence (f := fun m => weighted m x t) (y_sum ht)
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    by_cases hn : n = 1
    · have hmem : 1 ∈ supported m :=
        ⟨one_ne_zero, fun p hp hd => (hp.not_dvd_one hd).elim⟩
      simp [f, hn, weighted, hmem, rank, y]
    have hmem : n ∉ supported m := by
      intro h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
      exact hm.not_ge ((h.2 p hp hd).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) hd))
    simp [f,hn,weighted,hmem]
  · refine Eventually.of_forall (fun m n => ?_)
    obtain ⟨ha,hb⟩ := weighted_bound m hx t n
    exact (Real.norm_of_nonneg ha).trans_le hb

lemma S_prime (hm : m.Prime) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    S (m+1) x t = (1-x*y m t)*S m x t := by
  have h := S_series m hx ht
  have hi := (hasSum_nat_add_iff' 1).mpr h
  have hi' := (hasSum_nat_add_iff' 1).mpr (S_series (m+1) hx ht)
  simp only [Finset.sum_range_one, P_zero, pow_zero, mul_one] at hi hi'
  have hs : HasSum (fun k => P m (1+t) (k+1) * x^(k+1))
      (S (m+1) x t - 1 + (x*y m t)*S m x t) := by
    apply (hi'.add (h.mul_left _)).congr_fun
    intro k
    rw [P_head hm (show 1 < 1+t by linarith),Transport.geo,pow_succ]
    unfold y
    ring
  linarith [hs.unique hi]

lemma S_step (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    atom m x t = log (S m x t) - log (S (m+1) x t) := by
  by_cases hm : m.Prime
  · obtain ⟨h1,h2⟩ := prime_pow_unit (show 1 < 1+t by linarith) hm
    have hp : 0 < 1-x*y m t := sub_pos.mpr
      ((mul_le_of_le_one_left h1.le hx.2).trans_lt h2)
    rw [atom,if_pos hm, S_prime hm hx ht,Real.log_mul hp.ne' (S_pos m hx ht).ne']
    ring
  have he : supported m = supported (m+1) := by
    ext n
    constructor
    · intro hn
      refine ⟨hn.1,fun p hp hd => ?_⟩
      have hmp := hn.2 p hp hd
      have hne : m ≠ p := fun he => hm (he ▸ hp)
      omega
    · exact fun hn => ⟨hn.1, fun p hp hd => (Nat.le_succ m).trans (hn.2 p hp hd)⟩
  simp only [atom,if_neg hm,S,weighted,he,sub_self]

lemma atom_nn (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) : 0 ≤ atom m x t := by
  unfold atom
  split
  next hm =>
    obtain ⟨h1,h2⟩ := prime_pow_unit (show 1 < 1+t by linarith) hm
    have hp : x*y m t ≤ 1 := (mul_le_of_le_one_left h1.le hx.2).trans h2.le
    exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hp)
      (sub_le_self _ (mul_nonneg hx.1 h1.le)))
  exact le_rfl

set_option maxHeartbeats 500000 in
lemma logS_sum (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    HasSum (fun p => logAtom m p x t) (log (S m x t)) := by
  rw [← hasSum_nat_add_iff' m]
  have he : ∑ i ∈ Finset.range m, logAtom m i x t = 0 := by
    exact Finset.sum_eq_zero (fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi)))
  rw [he,sub_zero]
  simp only [logAtom,Nat.le_add_left,if_true]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => atom_nn (i+m) hx ht)]
  have eq (N : ℕ) : ∑ i ∈ Finset.range N, atom (i+m) x t =
      log (S m x t) - log (S (N+m) x t) := by
    have e := Finset.sum_range_sub' (fun i => log (S (i+m) x t)) N
    simpa only [S_step _ hx ht, Nat.succ_add, zero_add] using e
  simp only [eq]
  have hm : Tendsto (fun n : ℕ => n+m) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n m) tendsto_id
  have hh := ((S_limit hx ht).comp hm).log one_ne_zero
  simpa [Function.comp_def] using hh.const_sub (log (S m x t))

end Whole.Small.Six
end
end PartSixEuler

/-! ## SixFactors -/
section PartSixFactors
/-! Holomorphic factors with the first prime powers cancelled. Primes below
the cutoff contribute just the numerator. The differentiation arguments
adapt DiskHolomorphic and ComplexEuler in the Farhi project. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Whole.Small.Six
variable {p m : ℕ} {t x : ℝ} {z w : ℂ}

def ρ : ℝ := 45/16
abbrev disk := ball (0:ℂ) ρ
lemma inside (hz : z ∈ disk) : ‖z‖ ≤ ρ := (by simpa [disk,mem_ball] using hz : ‖z‖ < ρ).le
lemma Ksub : K ⊆ disk := by
  intro z hz
  simpa [disk,mem_ball] using (memK.mp hz).trans_lt (by norm_num [R,ρ] : R < ρ)
lemma Cut (hm : Cutoff m) : 3 ≤ m ∧ m ≤ 7 := by unfold Cutoff at hm; omega
lemma CutPrime (hm : Cutoff m) : m.Prime := by
  rcases hm with rfl|rfl|rfl <;> decide

def single (z v : ℂ) := z*Complex.log (1-v)-Complex.log (1-z*v)
def fac (p : ℕ) (z : ℂ) (t : ℝ) := (y p t:ℂ)/(1-z*(y p t:ℂ))
def corr (m p : ℕ) (z : ℂ) (t : ℝ) :=
  if p.Prime then
    if m ≤ p then single z (y p t) else z*Complex.log (1-(y p t:ℂ))
  else 0
def corrD (m p : ℕ) (z : ℂ) (t : ℝ) :=
  if p.Prime then
    if m ≤ p then -(z*(z-1)*(log p:ℂ))*(fac p 1 t * fac p z t)
    else z*(log p:ℂ)*fac p 1 t
  else 0
def corSum (m : ℕ) (z : ℂ) (t : ℝ) := ∑' p, corr m p z t
def T (m : ℕ) (z : ℂ) := z*(Zeta.γ:ℂ) + ∑' p, corrD m p z 0
def L (m : ℕ) (h : ℝ) (z : ℂ) (t : ℝ) :=
  z*(log (Zeta.Z t):ℂ) + corSum m z t - ((h*t:ℝ):ℂ)
def G (m : ℕ) (h : ℝ) (z : ℂ) (t : ℝ) := Complex.exp (L m h z t)
def W (m : ℕ) (h : ℝ) (z : ℂ) := G m h z 0 * (T m z - h)
def Q (m : ℕ) (h : ℝ) (z : ℂ) (t : ℝ) :=
  Complex.exp (z*(log (S 2 1 t):ℂ) + corSum m z t - ((h*t:ℝ):ℂ))

lemma L_zero (m : ℕ) (h : ℝ) (z : ℂ) : L m h z 0 = corSum m z 0 := by simp [L,Zeta.Z]
lemma y_zero (p : ℕ) : y p 0 = 1/(p:ℝ) := by simp [y,Real.rpow_neg_one]
lemma y_size (hp : 2 ≤ (p:ℝ)) (ht : 0 ≤ t) :
    y p t ∈ Icc (0:ℝ) (1/p) ∧ 1/(p:ℝ)-y p t ≤ t*log p/p := by
  have hp' : (0:ℝ) < p := by linarith
  have h := Real.rpow_le_rpow_of_exponent_le (x := (p:ℝ)) (by linarith)
    (by linarith : -(1+t) ≤ -(1+(0:ℝ)))
  refine ⟨⟨Real.rpow_nonneg hp'.le _,h.trans_eq (y_zero p)⟩,?_⟩
  unfold y
  rw [show -(1+t) = -1 + -t by ring,rpow_add hp',rpow_neg_one,rpow_def_of_pos hp' (-t),
    div_sub' hp'.ne',div_le_div_iff_of_pos_right hp']
  field_simp
  linarith [Real.add_one_le_exp (-(log p * t))]

lemma sep {a : ℝ} (ha : a < 1) (hw : ‖w‖ ≤ a) :
    1-a ≤ ‖1-w‖ ∧ 1-w ∈ Complex.slitPlane ∧ 1-w ≠ 0 := by
  have hl := norm_sub_norm_le (1:ℂ) w
  rw [norm_one] at hl
  refine ⟨by linarith,Complex.mem_slitPlane_iff.mpr (Or.inl ?_),norm_pos_iff.mp (by linarith)⟩
  simp only [Complex.sub_re,Complex.one_re]
  linarith [Complex.re_le_norm w]

lemma ynorm (hp : 2 ≤ (p:ℝ)) (ht : 0 ≤ t) : ‖(y p t:ℂ)‖ ≤ 1/p := by
  have h := (y_size hp ht).1
  rw [Complex.norm_of_nonneg h.1]
  exact h.2

lemma sep1 (hp : 2 ≤ (p:ℝ)) (ht : 0 ≤ t) :
    1/2 ≤ ‖1-(y p t:ℂ)‖ ∧ 1-(y p t:ℂ) ∈ Complex.slitPlane ∧ 1-(y p t:ℂ) ≠ 0 := by
  have h := sep (show (1:ℝ)/2 < 1 by norm_num)
    ((ynorm hp ht).trans (one_div_le_one_div_of_le (by norm_num) hp))
  exact ⟨by linarith [h.1],h.2⟩

lemma zynorm (hp : 2 ≤ (p:ℝ)) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) : ‖z*(y p t:ℂ)‖ ≤ ρ/p := by
  rw [norm_mul]
  exact (mul_le_mul hz (ynorm hp ht) (norm_nonneg _) (by norm_num [ρ])).trans_eq (by ring)

lemma sepZ (hp : 3 ≤ (p:ℝ)) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) :
    1/16 ≤ ‖1-z*(y p t:ℂ)‖ ∧ 1-z*(y p t:ℂ) ∈ Complex.slitPlane ∧ 1-z*(y p t:ℂ) ≠ 0 := by
  have h := sep (show ρ/3 < 1 by norm_num [ρ])
    ((zynorm (by linarith : 2 ≤ (p:ℝ)) ht hz).trans
       (div_le_div_of_nonneg_left (by norm_num [ρ]) (by norm_num) hp))
  exact ⟨by norm_num [ρ] at h; linarith [h.1],h.2⟩

lemma corr_deriv (hm : Cutoff m) (p : ℕ) (hz : ‖z‖ ≤ ρ) (ht : 0 ≤ t) :
    HasDerivAt (corr m p z) (corrD m p z t) t := by
  by_cases hp : p.Prime
  · have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hr : HasDerivAt (y p) (-log p * y p t) t :=
      Zeta.dk (by linarith : (0:ℝ) < p) t
    obtain ⟨_,h1,h1'⟩ := sep1 hp' ht
    have hd := hasDerivAt_id' (y p t:ℂ)
    have hg := ((hd.const_sub 1).clog h1).const_mul z
    by_cases hmp : m ≤ p
    · obtain ⟨_,h2,h2'⟩ := sepZ (by exact_mod_cast (Cut hm).1.trans hmp : 3 ≤ (p:ℝ)) ht hz
      have hu := (hg.sub (((hd.const_mul z).const_sub 1).clog h2)).comp_ofReal
      have hv : HasDerivAt (fun v : ℝ => single z v)
          (z*(z-1)*y p t/((1-(y p t:ℂ))*(1-z*y p t))) (y p t) := by
        convert hu using 1
        field_simp
        ring
      simp only [corrD,if_pos hp,if_pos hmp]
      have he : corr m p z = fun u => single z (y p u) := by ext1; simp [corr,hp,hmp]
      rw [he]
      convert hv.scomp t hr using 1
      erw [Complex.real_smul]
      simp only [Complex.ofReal_mul,Complex.ofReal_neg,fac,one_mul,div_eq_mul_inv,mul_inv_rev]
      ring
    have he : corr m p z = fun u => z * Complex.log (1-(y p u:ℂ)) := by
      ext1; simp [corr,hp,hmp]
    rw [he,corrD,if_pos hp,if_neg hmp]
    convert hg.comp_ofReal.scomp t hr using 1
    erw [Complex.real_smul]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,fac,one_mul,div_eq_mul_inv]
    ring
  simpa [corr,corrD,hp,show corr m p z = fun _ => 0 by ext1; simp [corr,hp]] using
    (hasDerivAt_const t (0:ℂ))
end Whole.Small.Six
end
end PartSixFactors

/-! ## SixSlope -/
section PartSixSlope
/-! Absolute bounds for the first derivative and its change, with a
summable majorant that is independent of the disk variable. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Whole.Small.Six
variable {p m : ℕ} {t x : ℝ} {z : ℂ}

def budget (p : ℕ) : ℝ := (p:ℝ)^(-(3/2:ℝ))
lemma bud_nn (p : ℕ) : 0 ≤ budget p := rpow_nonneg (Nat.cast_nonneg p) _
lemma bud_sum : Summable budget := Real.summable_nat_rpow.mpr (by norm_num)
lemma bud_bound : (∑' p, budget p) ≤ 3 := Zeta.pseries_bound

lemma log_budget (hp : 2 ≤ (p:ℝ)) :
    log p/(p:ℝ)^2 ≤ 2 * budget p ∧ log p ^ 2 / (p:ℝ)^2 ≤ 16 * budget p := by
  have hp' : (0:ℝ) < p := by linarith
  have he : (p:ℝ)^(1/2:ℝ) = budget p * (p:ℝ)^2 := by
    rw [budget,← Real.rpow_two,← Real.rpow_add hp']
    norm_num
  have h1 := log_le_rpow_div hp'.le (by norm_num : (0:ℝ)<1/2)
  have h2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ (p:ℝ)))
    (log_le_rpow_div hp'.le (by norm_num : (0:ℝ)<1/4)) 2
  rw [div_pow,← Real.rpow_mul_natCast hp'.le,
    show (1/4:ℝ)*(↑(2:ℕ):ℝ) = 1/2 by norm_num] at h2
  norm_num at h2; constructor <;> rw [div_le_iff₀ (by positivity),mul_assoc,← he] <;> linarith

lemma fac_bound (hp : 2 ≤ (p:ℝ)) (ht : 0 ≤ t) (d : ℝ) (hd : 0 < d)
    (h : ∀ u ≥ 0, 1/d ≤ ‖1-z*(y p u:ℂ)‖) :
    ‖fac p z t‖ ≤ d/p ∧ ‖fac p z t-fac p z 0‖ ≤ d^2*t*log p/p := by
  obtain ⟨hr,hu⟩ := y_size hp ht
  have h1 := h t ht
  have h2 := h 0 le_rfl
  have h1' := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h1)
  have h2' := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2)
  constructor
  · rw [fac,norm_div,Complex.norm_of_nonneg hr.1]
    exact (div_le_div₀ (by positivity) hr.2 (by positivity) h1).trans_eq (by simp only [div_eq_mul_inv,one_mul,inv_inv]; ring)
  rw [fac,fac,show (y p t:ℂ)/(1-z*y p t)-(y p 0:ℂ)/(1-z*y p 0) =
    ((y p t:ℂ)-(y p 0:ℂ))/((1-z*y p t)*(1-z*y p 0)) by
      rw [div_sub_div _ _ h1' h2']; congr 1; ring,norm_div,norm_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  have h3 := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  have h4 : |y p t-y p 0| ≤ t*log p/p := by
    rw [y_zero,abs_of_nonpos (sub_nonpos.mpr hr.2),neg_sub]; exact hu
  exact (div_le_div₀ ((abs_nonneg _).trans h4) h4 (by positivity) h3).trans_eq (by simp only [div_eq_mul_inv,one_mul,mul_inv_rev,inv_inv]; ring)

set_option maxHeartbeats 500000 in
lemma corrD_bounds (hm : Cutoff m) (p : ℕ) (hz : ‖z‖ ≤ ρ) (ht : 0 ≤ t) :
    ‖corrD m p z t‖ ≤ 704*budget p ∧
    ‖corrD m p z t-corrD m p z 0‖ ≤ 110000*t*budget p := by
  by_cases hp : p.Prime
  case neg =>
    have hb := bud_nn p
    simp only [corrD,if_neg hp,sub_zero,norm_zero]
    constructor <;> positivity
  have h2p : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ (p:ℝ))
  have hf (u) (hu : 0 ≤ u) := fac_bound (z := 1) h2p hu 2 (by norm_num)
    (fun v hv => by simpa only [one_mul] using (sep1 h2p hv).1)
  obtain ⟨h1,h2⟩ := hf t ht
  have h5 := (hf 0 le_rfl).1
  have hbound (a b : ℝ) (ha : a ≤ 352*log p/(p:ℝ)^2)
      (hb : b ≤ 6336*t*log p^2/(p:ℝ)^2) :
      a ≤ 704*budget p ∧ b ≤ 110000*t*budget p := by
    obtain ⟨hu,hv⟩ := log_budget h2p
    refine ⟨ha.trans ?_,hb.trans ?_⟩
    · rw [mul_div_assoc]
      linarith
    rw [mul_div_assoc]
    have hn := mul_nonneg ht (bud_nn p)
    linarith [mul_le_mul_of_nonneg_left hv ht]
  by_cases hmp : m ≤ p
  · have h3p : 3 ≤ (p:ℝ) := by exact_mod_cast (Cut hm).1.trans hmp
    have hv : ‖-(z*(z-1)*(log p:ℂ))‖ ≤ 11*log p := by
      rw [norm_neg,norm_mul,Complex.norm_of_nonneg hl,norm_mul]
      apply mul_le_mul_of_nonneg_right _ hl
      unfold ρ at hz
      have he : ‖z-1‖ ≤ 61/16 := by linarith [norm_sub_le z 1,norm_one (α := ℂ)]
      nlinarith [norm_nonneg (z-1)]
    obtain ⟨h3,h4⟩ := fac_bound h2p ht 16 (by norm_num) (fun v hv => (sepZ h3p hv hz).1)
    simp only [corrD,if_pos hp,if_pos hmp]
    refine hbound _ _ ?_ ?_
    · rw [norm_mul,norm_mul]
      exact (mul_le_mul hv (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) (by positivity)
        (by positivity)).trans_eq (by ring)
    rw [← mul_sub,norm_mul,show fac p 1 t * fac p z t - fac p 1 0 * fac p z 0 =
      (fac p 1 t - fac p 1 0)*fac p z t+fac p 1 0*(fac p z t - fac p z 0) by ring]
    apply (mul_le_mul hv (norm_add_le _ _) (norm_nonneg _) (by positivity)).trans
    rw [norm_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
      (mul_le_mul h5 h4 (norm_nonneg _) (by positivity))) (by positivity : 0 ≤ 11*log p)).trans_eq
        (by ring)
  simp only [corrD,if_pos hp,if_neg hmp]
  have hv : ‖z*(log p:ℂ)‖ ≤ 3 * log p := by
    rw [norm_mul,Complex.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right (hz.trans (by norm_num [ρ])) hl
  have hp6 : (p:ℝ) ≤ 6 := by exact_mod_cast (show p ≤ 6 by have := Cut hm; omega)
  refine hbound _ _ ?_ ?_
  · rw [norm_mul]
    apply (mul_le_mul hv h1 (norm_nonneg _) (by positivity)).trans
    field_simp
    nlinarith
  rw [← mul_sub,norm_mul]
  apply (mul_le_mul hv h2 (norm_nonneg _) (by positivity)).trans
  field_simp
  linarith [mul_le_mul_of_nonneg_left hp6 (by positivity : 0 ≤ t*log p ^2),
    show 0 ≤ t*log p ^2 by positivity]
end Whole.Small.Six
end
end PartSixSlope

/-! ## SixProduct -/
section PartSixProduct
/-! The logarithm of the product. Uniform convergence on a disk slightly
larger than K permits holomorphic summation including the boundary. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Whole.Small.Six
variable {p m : ℕ} {t a b : ℝ} {z w : ℂ}

lemma log_residual (hw : ‖w‖ ≤ a) (hb : ‖w‖ ≤ b) (hb' : b < 1) :
    ‖Complex.log (1-w)+w‖ ≤ a^2*(1-b)⁻¹/2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -w)
    (by rw [norm_neg]; exact hb.trans_lt hb')
  rw [norm_neg,sub_neg_eq_add,← sub_eq_add_neg] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    (inv_anti₀ (sub_pos.mpr hb') (sub_le_sub_left hb _))
    (by exact inv_nonneg.mpr (sub_nonneg.mpr (hb.trans hb'.le))) (sq_nonneg _)) (by norm_num))

lemma log_head (hp : 2 ≤ (p:ℝ)) (ht : 0 ≤ t) :
    ‖Complex.log (1-(y p t:ℂ))‖ ≤ 1/((p:ℝ)-1) := by
  have hr := (y_size hp ht).1
  have h := hr.2.trans (one_div_le_one_div_of_le (by norm_num) hp)
  have hp' : 0 < 1-y p t := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_log hp'.le,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos hp'.le
      (sub_le_self _ hr.1)),← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr hp')).trans
  rw [sub_le_iff_le_add,← one_div]
  refine (one_div_le_one_div_of_le (by linarith [one_div_le_one_div_of_le (by norm_num) hp] : 0 < 1-1/(p:ℝ))
      (sub_le_sub_left hr.2 _)).trans_eq ?_
  have h2 : (p:ℝ)-1 ≠ 0 := by linarith
  rw [show 1-1/(p:ℝ) = ((p:ℝ)-1)/p by field_simp]
  field_simp
  ring

lemma corr_large (hp : 5 ≤ (p:ℝ)) (hmp : m ≤ p) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) :
    ‖corr m p z t‖ ≤ 11/(p:ℝ)^2 := by
  by_cases hp' : p.Prime
  case neg =>
    rw [corr,if_neg hp',norm_zero]; positivity
  have hp2 : 2 ≤ (p:ℝ) := by linarith
  have hy := ynorm hp2 ht
  have hzy := zynorm hp2 ht hz
  have h1 := log_residual hy (hy.trans (one_div_le_one_div_of_le (by norm_num) hp))
    (by norm_num)
  have h2 := log_residual hzy (hzy.trans (div_le_div_of_nonneg_left (by norm_num [ρ])
    (by norm_num) hp)) (by norm_num [ρ])
  rw [corr,if_pos hp',if_pos hmp,single,show z * Complex.log (1-(y p t:ℂ)) -
    Complex.log (1-z*(y p t:ℂ)) =
    z * (Complex.log (1-(y p t:ℂ)) + y p t) -
    (Complex.log (1-z*(y p t:ℂ)) + z*y p t) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (mul_le_mul hz h1 (norm_nonneg _) (by norm_num [ρ])) h2).trans
  unfold ρ
  have hp0 : 0 < (p:ℝ) := by linarith
  norm_num
  field_simp
  norm_num

def boundC (p : ℕ) := if 7 ≤ p then 11/(p:ℝ)^2 else 20

lemma boundC_sum : Summable boundC := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ) < -1)).mul_left 11
  apply h.congr_atTop
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [boundC, if_pos hn,Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two,div_eq_mul_inv]

lemma corr_bound (hm : Cutoff m) (p : ℕ) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) :
    ‖corr m p z t‖ ≤ boundC p := by
  by_cases h7 : 7 ≤ p
  · rw [boundC,if_pos h7]
    exact corr_large (by exact_mod_cast (show 5 ≤ p by omega)) ((Cut hm).2.trans h7) ht hz
  rw [boundC,if_neg h7]
  by_cases hp : p.Prime
  case neg => simp [corr,hp]
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hu : ‖z * Complex.log (1-(y p t:ℂ))‖ ≤ 3 := by
    rw [norm_mul]
    have h := (log_head hp2 ht).trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by linarith : 1 ≤ (p:ℝ)-1))
    exact (mul_le_mul hz h (norm_nonneg _) (by norm_num [ρ])).trans (by norm_num [ρ])
  rw [corr,if_pos hp]
  by_cases hmp : m ≤ p
  · rw [if_pos hmp,single]
    apply (norm_sub_le _ _).trans
    have hp3 : 3 ≤ (p:ℝ) := by exact_mod_cast (Cut hm).1.trans hmp
    have hw := (zynorm hp2 ht hz).trans
      (div_le_div_of_nonneg_left (by norm_num [ρ]) (by norm_num) hp3)
    have hb := log_residual hw hw (by norm_num [ρ])
    have hv := norm_sub_le (Complex.log (1-z*(y p t:ℂ))+z*y p t) (z*y p t)
    rw [add_sub_cancel_right] at hv
    norm_num [ρ] at hw hb hv
    linarith
  rw [if_neg hmp]; linarith

lemma C_sum (hm : Cutoff m) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) : Summable (fun p => corr m p z t) :=
  boundC_sum.of_norm_bounded (fun p => corr_bound hm p ht hz)

lemma C_cont (hm : Cutoff m) (hz : ‖z‖ ≤ ρ) : ContinuousOn (corSum m z) (Ici 0) := by
  apply continuousOn_tsum (f := fun p => corr m p z) _ boundC_sum
  · exact fun p _ ht => corr_bound hm p ht hz
  · exact fun p _ ht => (corr_deriv hm p hz ht).continuousAt.continuousWithinAt

lemma C_diff (hm : Cutoff m) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => corSum m z t) K := by
  apply DifferentiableOn.mono _ Ksub
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun p z => corr m p z t) boundC_sum
  · intro p z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases hp : p.Prime
    · by_cases hmp : m ≤ p
      · have hs := (sepZ (by exact_mod_cast (Cut hm).1.trans hmp : 3 ≤ (p:ℝ)) ht (inside hz)).2.1
        simp only [corr,if_pos hp,if_pos hmp,single]
        fun_prop (disch := exact hs)
      simp only [corr,if_pos hp,if_neg hmp]
      fun_prop
    simp only [corr,if_neg hp]
    fun_prop
  · exact isOpen_ball
  · exact fun p _ hz => corr_bound hm p ht (inside hz)
end Whole.Small.Six
end
end PartSixProduct

/-! ## SixTaylor -/
section PartSixTaylor
/-! The linear term and a uniform second-order remainder for the
logarithm, by the mean value theorem on [0,t]. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Whole.Small.Six
variable {p m : ℕ} {t h : ℝ} {z : ℂ}

lemma D_sum (hm : Cutoff m) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) :
    Summable (fun p => corrD m p z t) :=
  (bud_sum.mul_left 704).of_norm_bounded (fun p => (corrD_bounds hm p hz ht).1)

lemma T_diff (hm : Cutoff m) : DifferentiableOn ℂ (T m) K := by
  apply DifferentiableOn.add (f := fun z : ℂ => z*(Zeta.γ:ℂ)) (by fun_prop)
  apply DifferentiableOn.mono _ Ksub
  apply Complex.differentiableOn_tsum_of_summable_norm (F := fun p z => corrD m p z 0)
    (bud_sum.mul_left 704)
  · intro p z hz
    apply DifferentiableAt.differentiableWithinAt
    by_cases hp : p.Prime
    · by_cases hmp : m ≤ p
      · have he := (sepZ (by exact_mod_cast (Cut hm).1.trans hmp : 3 ≤ (p:ℝ)) le_rfl (inside hz)).2.2
        have hi : DifferentiableAt ℂ (fun z => fac p z 0) z := by
          unfold fac; fun_prop (disch := exact he)
        simp only [corrD,if_pos hp,if_pos hmp]
        exact (by fun_prop : DifferentiableAt ℂ (fun z => -(z*(z-1)*(log p:ℂ))) z).mul
          (hi.const_mul (fac p 1 0))
      simp only [corrD,if_pos hp,if_neg hmp]
      fun_prop
    simp only [corrD,if_neg hp]
    fun_prop
  · exact isOpen_ball
  · exact fun p _ hz => (corrD_bounds hm p (inside hz) le_rfl).1

lemma entry_error (hm : Cutoff m) (p : ℕ) (hz : ‖z‖ ≤ ρ) (ht : 0 < t) :
    ‖corr m p z t-corr m p z 0‖ ≤ 704*t*budget p ∧
    ‖corr m p z t-corr m p z 0-(t:ℂ)*corrD m p z 0‖ ≤ 110000*t^2*budget p := by
  constructor
  · have hd (u) (hu : u ∈ Icc (0:ℝ) t) := (corr_deriv hm p hz hu.1).hasDerivWithinAt (s := Icc 0 t)
    have hb (u) (hu : u ∈ Icc (0:ℝ) t) := (corrD_bounds hm p hz hu.1).1
    have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
    rw [sub_zero,Real.norm_of_nonneg ht.le] at he
    exact he.trans_eq (by ring)
  let f := fun u : ℝ => corr m p z u-(u:ℂ)*corrD m p z 0
  have hd (u) (hu : u ∈ Icc (0:ℝ) t) :
      HasDerivWithinAt f (corrD m p z u-corrD m p z 0) (Icc 0 t) u := by
    have h := (corr_deriv hm p hz hu.1).sub ((hasDerivAt_id' u).ofReal_comp.mul_const (corrD m p z 0))
    simp only [Complex.ofReal_one,one_mul] at h
    exact h.hasDerivWithinAt
  have hb (u) (hu : u ∈ Icc (0:ℝ) t) :
      ‖corrD m p z u-corrD m p z 0‖ ≤ 110000*t*budget p :=
    (corrD_bounds hm p hz hu.1).2.trans (mul_le_mul_of_nonneg_right
      (by linarith [hu.2]) (bud_nn p))
  have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  simp only [f,Complex.ofReal_zero,zero_mul,sub_zero,Real.norm_of_nonneg ht.le] at he
  rw [sub_right_comm]
  exact he.trans_eq (by ring)

lemma sum_bound {f : ℕ → ℂ} {a : ℝ} (ha : 0 ≤ a) (hb : ∀ p, ‖f p‖ ≤ a*budget p) :
    ‖∑' p, f p‖ ≤ a * 3 := by
  have hs := (bud_sum.mul_left a).of_nonneg_of_le (fun p => norm_nonneg (f p)) hb
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb (bud_sum.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left bud_bound ha

lemma T_bound (hm : Cutoff m) (hh : 0 ≤ h) (hh' : h ≤ 4.65) (hz : ‖z‖ ≤ ρ) :
    ‖T m z - h‖ ≤ 2200 := by
  have hg : 0 ≤ Zeta.γ := by unfold Zeta.γ; linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hu := sum_bound (by norm_num : (0:ℝ) ≤ 704) (fun p => (corrD_bounds hm p hz le_rfl).1)
  rw [T]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_of_nonneg hh]
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul,Complex.norm_of_nonneg hg]
  have he := mul_le_mul hz (Real.eulerMascheroniConstant_lt_two_thirds.le) hg (by norm_num [ρ])
  unfold ρ at he
  linarith

lemma log_error (hm : Cutoff m) (hh : 0 ≤ h) (hh' : h ≤ 4.65)
    (hz : ‖z‖ ≤ ρ) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖L m h z t-L m h z 0‖ ≤ 2200*t ∧
    ‖L m h z t-L m h z 0-(t:ℂ)*(T m z-h)‖ ≤ 331000*t^2 := by
  have h0 := ht.1
  have h1 := C_sum hm ht.1.le hz
  have h2 := C_sum hm le_rfl hz
  have h3 := D_sum hm le_rfl hz
  obtain ⟨hv,hw,hu⟩ := Zeta.log_bounds ht
  constructor
  · have he : L m h z t-L m h z 0 = z*(log (Zeta.Z t):ℂ) -
        ((h*t:ℝ):ℂ) + (corSum m z t - corSum m z 0) := by rw [L_zero,L]; ring
    rw [he,corSum,corSum,← h1.tsum_sub h2]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) (sum_bound (by positivity : 0 ≤ 704*t)
      (fun p => (entry_error hm p hz ht.1).1))).trans
    rw [norm_mul,Complex.norm_of_nonneg hv,Complex.norm_of_nonneg (mul_nonneg hh h0.le)]
    have ha := mul_le_mul hz hw hv (by norm_num [ρ])
    unfold ρ at ha
    nlinarith
  have he : L m h z t-L m h z 0-(t:ℂ)*(T m z-h) =
      z*((log (Zeta.Z t)-Zeta.γ*t:ℝ):ℂ) +
      (corSum m z t-corSum m z 0-(t:ℂ)*(∑' p, corrD m p z 0)) := by
    rw [L_zero,L,T]; push_cast; ring
  rw [he,corSum,corSum,← h1.tsum_sub h2,← tsum_mul_left,
    ← (h1.sub h2).tsum_sub (h3.mul_left (t:ℂ))]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add (mul_le_mul hz hu (abs_nonneg _) (by norm_num [ρ]))
    (sum_bound (by positivity : 0 ≤ 110000*t^2) (fun p => (entry_error hm p hz ht.1).2))).trans
  unfold ρ
  nlinarith [sq_nonneg t]
end Whole.Small.Six
end
end PartSixTaylor

/-! ## SixAxis -/
section PartSixAxis
/-! Identify the regularized Euler product and prove the real-axis identities. -/
noncomputable section
open Real Set Filter Topology
namespace Whole.Small.Six
variable {p m : ℕ} {t x : ℝ} {z : ℂ}

lemma log_atom (m p : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    corr m p x t = (logAtom m p x t:ℂ) - x*(logAtom 2 p 1 t:ℂ) := by
  by_cases hp : p.Prime
  · obtain ⟨h1,h2⟩ := prime_pow_unit (show 1 < 1+t by linarith) hp
    have hy : 0 ≤ 1-y p t := sub_nonneg.mpr h2.le
    have hyx : 0 ≤ 1-x*y p t := sub_nonneg.mpr ((mul_le_of_le_one_left h1.le hx.2).trans h2.le)
    by_cases hm : m ≤ p <;>
      simp only [corr,logAtom,atom,hp,hm,hp.two_le,if_true,if_false,single,one_mul,Complex.ofReal_neg,
        Complex.ofReal_log hy,Complex.ofReal_log hyx,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_mul,Complex.ofReal_zero] <;> ring
  simp [corr,logAtom,atom,hp]

lemma C_axis (m : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    corSum m x t = (log (S m x t):ℂ) - x*(log (S 2 1 t):ℂ) := by
  have h1 := Complex.hasSum_ofReal.mpr (logS_sum m hx ht)
  have h2 := Complex.hasSum_ofReal.mpr (logS_sum 2 (right_mem_Icc.mpr zero_le_one) ht)
  exact ((h1.sub (h2.mul_left (x:ℂ))).congr_fun (fun p => log_atom m p hx ht)).tsum_eq

lemma total_axis (m : ℕ) (h : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    (total m h x t:ℂ) = Complex.exp ((log (S m x t):ℂ)-((h*t:ℝ):ℂ)) := by
  have he : total m h x t = Real.exp (-h*t) * S m x t :=
    (((S_series m hx ht).mul_left (Real.exp (-h*t))).congr_fun
      (fun j => mul_assoc _ _ _)).tsum_eq
  rw [he,← Complex.ofReal_sub,← Complex.ofReal_exp,Real.exp_sub,Real.exp_log (S_pos m hx ht),
    neg_mul,Real.exp_neg,div_eq_mul_inv,mul_comm]

theorem agrees (m : ℕ) (h : ℝ) : Agrees m h (G m h) (Q m h) := by
  constructor
  · intro x hx t ht
    have hx' := Ioo_subset_Icc_self hx
    rw [total_axis m h hx' ht.1,lead,G,L,C_axis m hx' ht.1,Zeta.log_pos_axis ht,
      ← S_two ht.1, log_mul ht.1.ne' (S_pos 2 (right_mem_Icc.mpr zero_le_one) ht.1).ne',
      ← Complex.exp_add,Complex.ofReal_add]
    congr 1
    ring
  intro x hx t ht
  have h0 : 0 < t := zero_lt_one.trans ht
  have hx' := Ioo_subset_Icc_self hx
  rw [total_axis m h hx' h0,Q,C_axis m hx' h0,add_sub_cancel]

lemma S_cont : ContinuousOn (S 2 1) (Ioi 0) := by
  intro t ht
  have h0 : 0 < t := ht
  have h : ContinuousOn (fun t => ∑' n : ℕ, y n t) (Ioi (t/2)) := by
    apply continuousOn_tsum (f := fun n => y n) _ (y_sum (by linarith : 0 < t/2))
    · intro n x hx
      have hx' : t/2 < x := hx
      rw [y,Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) (-(1+x)))]
      by_cases hn : n = 0
      · rw [hn,y,Nat.cast_zero,zero_rpow (by linarith : -(1+x) ≠ 0),zero_rpow (by linarith : -(1+t/2) ≠ 0)]
      exact Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by linarith)
    · intro n
      by_cases hn : n = 0
      · refine continuousOn_const.congr (f := fun _ => (0:ℝ)) ?_
        intro x hx
        have hx' : t/2 < x := hx
        change y n x = 0; rw [hn,y,Nat.cast_zero,zero_rpow (by linarith : -(1+x) ≠ 0)]
      exact fun x _ => (Zeta.dk (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0:ℝ) < n)
        x).continuousAt.continuousWithinAt
  have he : ContinuousOn (S 2 1) (Ioi (t/2)) := by
    apply h.congr
    intro x hx
    exact S_two ((by linarith : 0 < t/2).trans hx)
  exact (he.continuousAt (lt_mem_nhds (by linarith : t/2 < t))).continuousWithinAt

lemma Z_cont : ContinuousOn Zeta.Z (Ioc 0 1) := by
  apply (continuousOn_id.mul (S_cont.mono Ioc_subset_Ioi_self)).congr
  intro t ht
  rw [Zeta.log_pos_axis ht,← S_two ht.1]
  rfl

lemma S_range (ht : t ∈ Ioi (1:ℝ)) : 1 ≤ S 2 1 t ∧ S 2 1 t ≤ 2 := by
  have h : 1 < t := ht
  have h0 : 0 < t := by linarith
  rw [S_two h0]
  constructor
  · have h1 := (y_sum h0).le_tsum 1 (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    simpa [y] using h1
  · refine ((y_sum h0).tsum_le_tsum (g := fun n => y n 1) ?_ (y_sum zero_lt_one)).trans ?_
    · intro n
      by_cases hn : n = 0
      · rw [hn,y,Nat.cast_zero,zero_rpow (by linarith : -(1+t) ≠ 0)]; exact rpow_nonneg (Nat.cast_nonneg _) _
      exact Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by linarith)
    have h1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := by norm_num
    simp only [y,Zeta.zeta h1]
    linarith [(Zeta.part_range h1).2]
end Whole.Small.Six
end
end PartSixAxis

/-! ## SixRealPart -/
section PartSixRealPart
/-! The real part is much smaller than a termwise absolute bound at 3.
Keeping this distinction bounds the exponential on the whole disk. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Whole.Small.Six
variable {p m : ℕ} {t h : ℝ} {z : ℂ}

lemma corr_two (hm : Cutoff m) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) : (corr m 2 z t).re ≤ 2 := by
  have hy := (y_size (by norm_num : 2 ≤ ((2:ℕ):ℝ)) ht).1
  norm_num at hy
  have hp : 0 < 1-y 2 t := by linarith [hy.2]
  have hlog : ‖Complex.log (1-(y 2 t:ℂ))‖ ≤ log 2 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_log hp.le,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos hp.le
        (sub_le_self _ hy.1)),← log_inv]
    apply Real.log_le_log (inv_pos.mpr hp)
    rw [← one_div,div_le_iff₀ hp]
    linarith [hy.2]
  rw [corr,if_pos Nat.prime_two,if_neg (by have := Cut hm; omega : ¬ m ≤ 2)]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  apply (mul_le_mul hz hlog (norm_nonneg _) (by norm_num [ρ])).trans
  unfold ρ
  linarith [Real.log_two_lt_d9]

lemma corr_three (m : ℕ) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) : (corr m 3 z t).re ≤ 4.2 := by
  have hy := log_head (by norm_num : 2 ≤ ((3:ℕ):ℝ)) ht
  have he := Complex.re_le_norm (z * Complex.log (1-(y 3 t:ℂ)))
  rw [norm_mul] at he
  have hu := he.trans (mul_le_mul hz hy (norm_nonneg _) (by norm_num [ρ]))
  replace hu := hu.trans (by norm_num [ρ] : ρ*(1/(((3:ℕ):ℝ)-1)) ≤ 45/32)
  rw [corr,if_pos (by decide : Nat.Prime 3)]
  split
  · rw [single,Complex.sub_re,Complex.log_re]
    have hd := (sepZ (by norm_num : 3 ≤ ((3:ℕ):ℝ)) ht hz).1
    have h := Real.log_le_log (by norm_num) hd
    rw [one_div,Real.log_inv,show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  linarith

lemma corr_five (m : ℕ) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) : (corr m 5 z t).re ≤ 0.71 := by
  apply (Complex.re_le_norm _).trans
  by_cases hmp : m ≤ 5
  · exact (corr_large (by norm_num : 5 ≤ ((5:ℕ):ℝ)) hmp ht hz).trans (by norm_num)
  rw [corr,if_pos (by decide : Nat.Prime 5),if_neg hmp,norm_mul]
  have hy := log_head (by norm_num : 2 ≤ ((5:ℕ):ℝ)) ht
  exact (mul_le_mul hz hy (norm_nonneg _) (by norm_num [ρ])).trans (by norm_num [ρ])

lemma C_upper (hm : Cutoff m) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) : (corSum m z t).re ≤ 9 := by
  let f := fun p => (corr m p z t).re
  let u := fun n : ℕ => 11 / ((n:ℝ) + 6)
  have hs := C_sum hm ht hz
  have hf : Summable f := (Complex.hasSum_re hs.hasSum).summable
  have htail : (∑' i : ℕ, f (i+7)) ≤ 11/6 := by
    apply le_of_tendsto ((summable_nat_add_iff 7).mpr hf).hasSum.tendsto_sum_nat
    refine Eventually.of_forall fun N => ?_
    have hb (i : ℕ) : f (i+7) ≤ u i - u (i+1) := by
      apply (Complex.re_le_norm _).trans
      have hi : 7 ≤ i+7 := by omega
      apply (corr_large (by exact_mod_cast (show 5 ≤ i+7 by omega) : 5 ≤ ((i+7:ℕ):ℝ))
        ((Cut hm).2.trans hi) ht hz).trans
      unfold u
      push_cast
      rw [show (i:ℝ)+1+6 = i+7 by ring]
      field_simp
      linarith
    refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
    rw [Finset.sum_range_sub']
    have h0 : u 0 = 11/6 := by norm_num [u]
    exact (sub_le_self _ (by unfold u; positivity)).trans_eq h0
  rw [corSum,Complex.re_tsum hs]
  change ∑' p, f p ≤ 9
  rw [hf.sum_add_tsum_nat_add 7 |>.symm]
  have hfront : ∑ i ∈ Finset.range 7, f i = f 2 + f 3 + f 5 := by
    have hn (i : ℕ) (hi : ¬ i.Prime) : f i = 0 := by simp [f,corr,hi]
    norm_num [Finset.sum_range_succ,hn 0 (by decide),hn 1 (by decide),hn 4 (by decide),hn 6 (by decide)]
  rw [hfront]
  have h2 : f 2 ≤ 2 := corr_two hm ht hz
  have h3 : f 3 ≤ 4.2 := corr_three m ht hz
  have h5 : f 5 ≤ 0.71 := corr_five m ht hz
  linarith

lemma exp_le (hm : Cutoff m) (ht : 0 ≤ t) (hz : ‖z‖ ≤ ρ) {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2) :
    Real.exp (z*(log a:ℂ) + corSum m z t).re ≤ 65536 := by
  have h := Complex.re_le_norm (z*(log a:ℂ))
  rw [norm_mul,Complex.norm_of_nonneg (Real.log_nonneg ha)] at h
  have h₀ := h.trans (mul_le_mul hz (Real.log_le_log (by linarith) ha')
    (Real.log_nonneg ha) (by norm_num [ρ]))
  unfold ρ at h₀
  rw [Complex.add_re,show (65536:ℝ) = 2^16 by norm_num,← Real.exp_log (by norm_num : (0:ℝ)<2^16),
    Real.log_pow,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  linarith [C_upper hm ht hz,Real.log_two_gt_d9]

lemma G_le (hm : Cutoff m) (hh : 0 ≤ h) (ht : t ∈ Icc (0:ℝ) 1) (hz : ‖z‖ ≤ ρ) :
    ‖G m h z t‖ ≤ 65536 := by
  have ha : 1 ≤ Zeta.Z t ∧ Zeta.Z t ≤ 2 := by
    rcases ht.1.eq_or_lt with rfl | hpos
    · norm_num [Zeta.Z]
    have hb := Zeta.rangeZ ⟨hpos,ht.2⟩
    exact ⟨hb.1,by linarith [hb.2,ht.2]⟩
  rw [G,L,Complex.norm_exp,Complex.sub_re,Complex.ofReal_re]
  exact (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hh ht.1))).trans
    (exp_le hm ht.1 hz ha.1 ha.2)

lemma Q_le (hm : Cutoff m) (hh : 0.73 ≤ h) (ht : t ∈ Ioi (1:ℝ)) (hz : ‖z‖ ≤ ρ) :
    ‖Q m h z t‖ ≤ big t := by
  have h0 := (zero_lt_one.trans (show 1 < t from ht)).le
  have ha := S_range ht
  rw [Q,Complex.norm_exp,Complex.sub_re,Complex.ofReal_re,sub_eq_add_neg,Real.exp_add,big]
  exact mul_le_mul ((exp_le hm h0 hz ha.1 ha.2).trans (by norm_num))
    (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by norm_num)
end Whole.Small.Six
end
end PartSixRealPart

/-! ## SixNumbers -/
section PartSixNumbers
noncomputable section
open Real
namespace Whole.Small.Six
def xentry (m p : ℕ) : ℝ :=
  if p.Prime then if m ≤ p then -(2*log p)/(((p:ℝ)-1)*(p-2))
  else 2*log p/((p:ℝ)-1) else 0
def X (m : ℕ) : ℝ := 2*Zeta.γ + ∑' p, xentry m p
end Whole.Small.Six
end
end PartSixNumbers

/-! ## SixX -/
section PartSixX
noncomputable section
open Real
namespace Whole.Small.Six

lemma D_at_two (m p : ℕ) : corrD m p 2 0 = (xentry m p:ℂ) := by
  by_cases hp : p.Prime
  · have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hf (z : ℂ) : fac p z 0 = 1/((p:ℂ)-z) := by
      rw [fac,y_zero,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
        show 1-z*(1/(p:ℂ)) = ((p:ℂ)-z)/p by field_simp]
      rw [div_div_div_cancel_right₀ hp']
    by_cases h : m ≤ p <;> simp only [corrD,hp,hf,xentry,h,if_true,if_false] <;>
      push_cast <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  simp [corrD,xentry,hp]

lemma xentry_sum {m : ℕ} (hm : Cutoff m) : Summable (xentry m) := by
  apply (bud_sum.mul_left 704).of_norm_bounded
  intro p
  rw [← Complex.norm_real,← D_at_two]
  exact (corrD_bounds hm p (by norm_num [ρ] : ‖(2:ℂ)‖ ≤ ρ) le_rfl).1

lemma T_at_two (m : ℕ) : T m 2 = (X m:ℂ) := by
  simp only [T,D_at_two,X,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_tsum]
end Whole.Small.Six
end
end PartSixX

/-! ## SixTail -/
section PartSixTail
/-! Verify all hypotheses of the analytic transfer for the actual product. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Whole.Small.Six
variable {m : ℕ} {t h : ℝ} {z : ℂ}

lemma G_diff (hm : Cutoff m) (h : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => G m h z t) K :=
  (((differentiableOn_id.mul_const _).add (C_diff hm ht)).sub_const _).cexp

lemma Q_diff (hm : Cutoff m) (h : ℝ) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun z => Q m h z t) K :=
  (((differentiableOn_id.mul_const _).add (C_diff hm ht)).sub_const _).cexp

lemma G_cont (hm : Cutoff m) (h : ℝ) (hz : ‖z‖ ≤ ρ) :
    ContinuousOn (G m h z) (Ioc 0 1) := by
  have hl := Z_cont.log (fun u hu => (zero_lt_one.trans_le (Zeta.rangeZ hu).1).ne')
  have hc := (C_cont hm hz).mono (show Ioc (0:ℝ) 1 ⊆ Ici 0 from fun _ hu => hu.1.le)
  have he : ContinuousOn (fun t : ℝ => ((h*t:ℝ):ℂ)) (Ioc 0 1) := by fun_prop
  exact (((Complex.continuous_ofReal.comp_continuousOn hl).const_mul z |>.add hc).sub he).cexp

lemma Q_cont (hm : Cutoff m) (h : ℝ) (hz : ‖z‖ ≤ ρ) :
    ContinuousOn (Q m h z) (Ioi 1) := by
  have hl := (S_cont.mono (Ioi_subset_Ioi zero_le_one)).log
    (fun u hu => (zero_lt_one.trans_le (S_range hu).1).ne')
  have hc := (C_cont hm hz).mono
    (show Ioi (1:ℝ) ⊆ Ici 0 from fun u hu => (zero_lt_one.trans (show 1 < u from hu)).le)
  have he : ContinuousOn (fun t : ℝ => ((h*t:ℝ):ℂ)) (Ioi 1) := by fun_prop
  exact (((Complex.continuous_ofReal.comp_continuousOn hl).const_mul z |>.add hc).sub he).cexp

lemma W_bound (hm : Cutoff m) (hh : 0 ≤ h) (hh' : h ≤ 4.65) (hz : ‖z‖ ≤ ρ) :
    ‖W m h z‖ ≤ 65536 * 2200 := by
  rw [W,norm_mul]
  exact mul_le_mul (G_le hm hh (left_mem_Icc.mpr zero_le_one) hz) (T_bound hm hh hh' hz)
    (norm_nonneg _) (by norm_num)

lemma Taylor (hm : Cutoff m) (hh : 0 ≤ h) (hh' : h ≤ 4.65) (hz : ‖z‖ ≤ ρ)
    (ht : t ∈ Ioc (0:ℝ) 1) : ‖G m h z t - G m h z 0 - (t:ℂ) * W m h z‖ ≤ 10^12 * t^2 := by
  have h0 := G_le hm hh (left_mem_Icc.mpr zero_le_one) hz
  by_cases hs : 2200*t ≤ 1
  · obtain ⟨ha,hb⟩ := log_error hm hh hh' hz ht
    let d := L m h z t - L m h z 0
    have hv : ‖Complex.exp d-1-d‖ ≤ (2200*t)^2 :=
      (Complex.norm_exp_sub_one_sub_id_le (ha.trans hs)).trans
        (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    have hf : G m h z t = G m h z 0 * Complex.exp d := by
      rw [G,G,← Complex.exp_add,show L m h z 0 + d = L m h z t by unfold d; ring]
    rw [hf,W,show G m h z 0 * Complex.exp d - G m h z 0 -
      (t:ℂ) * (G m h z 0 * (T m z - h)) =
      G m h z 0 * ((Complex.exp d-1-d) + (d-(t:ℂ)*(T m z - h))) by ring,norm_mul]
    apply (mul_le_mul h0 ((norm_add_le _ _).trans (add_le_add hv hb)) (norm_nonneg _)
      (by norm_num)).trans
    nlinarith [sq_nonneg t]
  have hw := W_bound hm hh hh' hz
  have hg := G_le hm hh (Ioc_subset_Icc_self ht) hz
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_of_nonneg ht.1.le]
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add hg h0))
    (mul_le_mul_of_nonneg_left hw ht.1.le)).trans
  nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) ht.1.le]

theorem analytic (hm : Cutoff m) (hh : 0.73 ≤ h) (hh' : h ≤ 4.65) :
    Bounds (G m h) (W m h) (Q m h) where
  gc _ hz := G_cont hm h (inside (Ksub hz))
  qc _ hz := Q_cont hm h (inside (Ksub hz))
  gd _ ht := G_diff hm h ht.1
  qd _ ht := Q_diff hm h (zero_lt_one.trans (show (1:ℝ) < _ from ht)).le
  wd := (G_diff hm h le_rfl).mul ((T_diff hm).sub_const _)
  g0 _ hz := (G_le hm (by linarith : 0 ≤ h) (left_mem_Icc.mpr zero_le_one)
    (inside (Ksub hz))).trans (by norm_num)
  w0 _ hz := (W_bound hm (by linarith) hh' (inside (Ksub hz))).trans (by norm_num)
  qbound _ hz _ ht := Q_le hm hh ht (inside (Ksub hz))
  taylor _ hz _ ht := Taylor hm (by linarith) hh' (inside (Ksub hz)) ht
end Whole.Small.Six
end

/-! Values of the two pole coefficients, including bounds for their signs. -/
noncomputable section
open Real Set Metric Filter Topology
namespace Whole.Small.Six
variable {p m : ℕ} {h : ℝ}

def c1 (m p : ℕ) : ℝ :=
  if p.Prime ∧ p < m then log (1-1/(p:ℝ)) else 0
def c2 (m p : ℕ) : ℝ :=
  if p.Prime then
    if m ≤ p then log (1 + 1/((p:ℝ)*(p-2))) else 2*log (1-1/(p:ℝ))
  else 0
def A (m : ℕ) := Real.exp (∑' p, c1 m p)
def B (m : ℕ) := Real.exp (∑' p, c2 m p)

lemma corr_one (m p : ℕ) : corr m p 1 0 = (c1 m p:ℂ) := by
  by_cases hp : p.Prime
  · have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have h : 0 ≤ 1-1/(p:ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num) hp2]
    by_cases hmp : m ≤ p
    · simp [corr,hp,hmp,c1,not_lt.mpr hmp,single]
    rw [corr,if_pos hp,if_neg hmp,c1,if_pos ⟨hp,not_le.mp hmp⟩,y_zero,one_mul,
      Complex.ofReal_log h,Complex.ofReal_sub,Complex.ofReal_one]
  simp [corr,c1,hp]

lemma corr_two_value (hm : Cutoff m) (p : ℕ) : corr m p 2 0 = (c2 m p:ℂ) := by
  by_cases hp : p.Prime
  · have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have h0 : (0:ℝ)<p := by linarith
    have h : 0 < 1-1/(p:ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num) hp2]
    rw [corr,if_pos hp,c2,if_pos hp,y_zero]
    by_cases hmp : m ≤ p
    · have hp3 : 3 ≤ (p:ℝ) := by exact_mod_cast (Cut hm).1.trans hmp
      have h' : 0 < 1-2*(1/(p:ℝ)) := by linarith [one_div_le_one_div_of_le (by norm_num) hp3]
      have he : 1 + 1/((p:ℝ)*(p-2)) = (1-1/(p:ℝ))^2 / (1-2*(1/(p:ℝ))) := by
        have hn : (p:ℝ)-2 ≠ 0 := by linarith
        field_simp
        ring
      rw [if_pos hmp,if_pos hmp,single,he,Real.log_div (pow_ne_zero 2 h.ne') h'.ne', Real.log_pow,
        Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_log h.le,Complex.ofReal_log h'.le]
      push_cast
      rfl
    rw [if_neg hmp,if_neg hmp,Complex.ofReal_mul,Complex.ofReal_log h.le,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]
  simp [corr,c2,hp]

lemma c_sum {z : ℂ} (hm : Cutoff m) (hz : ‖z‖ ≤ ρ) {f : ℕ → ℝ}
    (he : ∀ p, corr m p z 0 = (f p:ℂ)) : Summable f := by
  apply boundC_sum.of_norm_bounded
  intro p
  rw [← Complex.norm_real,← he]
  exact corr_bound hm p le_rfl hz

lemma c1_sum (hm : Cutoff m) : Summable (c1 m) :=
  c_sum hm (by norm_num [ρ] : ‖(1:ℂ)‖ ≤ ρ) (corr_one m)
lemma c2_sum (hm : Cutoff m) : Summable (c2 m) :=
  c_sum hm (by norm_num [ρ] : ‖(2:ℂ)‖ ≤ ρ) (corr_two_value hm)

lemma G_one (m : ℕ) (h : ℝ) : G m h 1 0 = (A m:ℂ) := by
  rw [G,L_zero,corSum,A,Complex.ofReal_exp,Complex.ofReal_tsum]
  simp only [corr_one]

lemma W_two (hm : Cutoff m) (h : ℝ) : W m h 2 = ((B m*(X m-h):ℝ):ℂ) := by
  rw [W,T_at_two,G,L_zero,corSum,B,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_exp,
    Complex.ofReal_tsum]
  simp only [corr_two_value hm]

lemma A_three : A 3 = 1/2 := by
  rw [A,tsum_eq_single 2]
  · rw [c1,if_pos (by decide : Nat.Prime 2 ∧ 2 < 3),Real.exp_log (by norm_num)]
    norm_num
  intro p hp
  exact if_neg (fun h => hp (by have := h.1.two_le; omega))

lemma A_seven : A 7 = 4/15 := by
  have hs := c1_sum (show Cutoff 7 by unfold Cutoff; omega)
  rw [A,← hs.sum_add_tsum_nat_add 7]
  have he (p : ℕ) : c1 7 (p+7) = 0 := if_neg (by omega)
  simp only [he,tsum_zero,add_zero]
  have ha (p : ℕ) (hp : ¬ p.Prime) : c1 7 p = 0 := if_neg (fun h => hp h.1)
  have hb (p : ℕ) (hp : p.Prime ∧ p < 7) : Real.exp (c1 7 p) = (1-1/(p:ℝ)) := by
    have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.1.two_le
    rw [c1,if_pos hp,Real.exp_log (by linarith [one_div_le_one_div_of_le (by norm_num) h])]
  norm_num [Finset.sum_range_succ,ha 0 (by decide),ha 1 (by decide),ha 4 (by decide),
    ha 6 (by decide),Real.exp_add,hb 2 (by decide),hb 3 (by decide),hb 5 (by decide)]

lemma B_lower (hm : Cutoff m) : 1/20 < B m := by
  have hs := c1_sum (show Cutoff 7 by unfold Cutoff; omega)
  have hb (p : ℕ) : 2*c1 7 p ≤ c2 m p := by
    by_cases hp : p.Prime
    case neg => simp [c1,c2,hp]
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    rw [c2,if_pos hp]
    by_cases hmp : m ≤ p
    · have hp3 : 3 ≤ (p:ℝ) := by exact_mod_cast (Cut hm).1.trans hmp
      have h2 : 0 ≤ (p:ℝ)-2 := by linarith
      rw [if_pos hmp]
      refine le_trans ?_ (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      rw [c1]
      split
      · have h0 : 0 ≤ 1-1/(p:ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num) hp2]
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (Real.log_nonpos h0 (sub_le_self _ (by positivity)))
      simp
    rw [if_neg hmp,c1,if_pos ⟨hp,(not_le.mp hmp).trans_le (Cut hm).2⟩]
  have h := Real.exp_le_exp.mpr ((hs.mul_left 2).tsum_le_tsum hb (c2_sum hm))
  rw [tsum_mul_left,two_mul,Real.exp_add,← A,A_seven] at h
  exact lt_of_lt_of_le (by norm_num) h

lemma B_upper : B 3 < 3 := by
  have hs := c2_sum (show Cutoff 3 by unfold Cutoff; omega)
  let u := fun n : ℕ => 1 / ((n:ℝ)+1)
  have htail : (∑' i : ℕ, c2 3 (i+3)) ≤ 1 := by
    apply le_of_tendsto ((summable_nat_add_iff 3).mpr hs).hasSum.tendsto_sum_nat
    refine Eventually.of_forall fun N => ?_
    have hb (i : ℕ) : c2 3 (i+3) ≤ u i - u (i+1) := by
      rw [c2]
      by_cases hp : (i+3).Prime
      · rw [if_pos hp,if_pos (by omega : 3 ≤ i+3)]
        unfold u
        push_cast
        rw [show (i:ℝ)+3-2=i+1 by ring]
        apply (Real.log_le_sub_one_of_pos (by positivity)).trans
        rw [add_sub_cancel_left]
        field_simp
        nlinarith
      rw [if_neg hp,sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
    rw [Finset.sum_range_sub']
    exact (sub_le_self _ (by unfold u; positivity)).trans_eq (by simp [u])
  have hf : ∑ i ∈ Finset.range 3, c2 3 i = -(2*Real.log 2) := by
    norm_num [Finset.sum_range_succ,c2,Nat.prime_two,show 1-(1:ℝ)/2=1/2 by norm_num,Real.log_div]
  rw [B,← hs.sum_add_tsum_nat_add 3,hf]
  exact lt_of_le_of_lt (Real.exp_le_one_iff.mpr (by linarith [Real.log_two_gt_d9])) (by norm_num)
end Whole.Small.Six
end

/-! Quantitative two-pole expansion for every rank. The numerical
location of X is separate from the analytic statement. -/
noncomputable section
open Real Set Filter Topology
namespace Whole.Small.Six

/-- The pole coefficient also agrees with the one-sided derivative of
the regularized Euler product, everywhere on the closed disk. -/
theorem G_deriv {m : ℕ} {h : ℝ} {z : ℂ} (hm : Cutoff m) (hh : 0.73 ≤ h)
    (hh' : h ≤ 4.65) (hz : z ∈ K) :
    HasDerivWithinAt (G m h z) (W m h z) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<c/10^12 by positivity))] with t ht ht1 htc
  have h0 : 0 ≤ t := ht
  rw [sub_zero,Real.norm_of_nonneg h0]; erw [Complex.real_smul]
  rcases h0.eq_or_lt with rfl|hp
  · simp
  have hc' := (lt_div_iff₀ (by norm_num : (0:ℝ)<10^12)).mp (show t < c/10^12 from htc)
  apply ((analytic hm hh hh').taylor z hz t ⟨hp,le_of_lt ht1⟩).trans
  nlinarith [mul_le_mul_of_nonneg_right hc'.le hp.le]

theorem coefficient {m : ℕ} (hm : Cutoff m) {h : ℝ} (hh : 0.73 ≤ h) (hh' : h ≤ 4.65) (j : ℕ) :
    |U m j 1 h - (A m + decay j * B m * (X m-h))| ≤ err j :=
  (analytic hm hh hh').error (CutPrime hm) (by linarith) (agrees m h) (G_one m h)
    (W_two hm h) j

theorem tail_of_ranges (hr : ∀ m, Cutoff m → Xrange m (X m)) : TailExpansion := by
  intro m hm
  exact ⟨A m,B m,X m,B_lower hm,fun h => by subst m; exact ⟨A_three,B_upper⟩,
    hr m hm,fun _ hh hh' j _ => coefficient hm hh hh' j⟩
end Whole.Small.Six
end
end PartSixTail
