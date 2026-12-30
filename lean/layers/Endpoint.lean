import Layers
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Expansion
import FarhiCrossing

/-! ## EightProfile -/
section PartEightProfile
/-! The discrete profile of Theorem 8. The exact minimizing rank is obtained
by locating the crossing between successive translates. -/
noncomputable section
open Real Filter Topology
namespace Whole.Eight

def Root (y : ℝ) := 1 < y ∧ y - 1 = log (2*y)

theorem root_exists : ∃ y, Root y := by
  let f (x : ℝ) := x - 1 - log (2*x)
  have hc : ContinuousOn f (Set.Icc 2 4) := by
    apply ContinuousOn.sub (by fun_prop)
    exact ContinuousOn.log (by fun_prop) (fun x hx => by
      have h : 2 ≤ x := hx.1
      positivity)
  have h₂ : f 2 < 0 := by
    unfold f
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have h₄ : 0 < f 4 := by
    unfold f
    rw [show (2:ℝ)*4 = 2^3 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo (by norm_num : (2:ℝ)≤4) hc ⟨h₂,h₄⟩
  exact ⟨y,by linarith [hy.1],sub_eq_zero.mp he⟩

variable {A C y : ℝ}

def profile (A C y v : ℝ) := A * exp (-(log 2) * v) + C * exp (log y * v)

def pivot (A C y : ℝ) := log (A / (2*C*(y-1))) / (log 2 + log y)

def pick (A C y v : ℝ) : ℤ := ⌊pivot A C y + v⌋ + 1

def Phi (A C y v : ℝ) : ℝ := profile A C y (pivot A C y + 1 - Int.fract (pivot A C y + v))

lemma profile_eq (hy : 1 < y) (A C v : ℝ) :
    profile A C y v = A * (2:ℝ)^(-v) + C * y^v := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos (by linarith : 0 < y), profile,mul_neg, neg_mul]

lemma profile_pos (ha : 0 < A) (hc : 0 < C) (y v : ℝ) : 0 < profile A C y v := by
  unfold profile
  positivity

lemma profile_cont (A C y : ℝ) : Continuous (profile A C y) := by unfold profile; fun_prop

private lemma pivot_step (ha : 0 < A) (hc : 0 < C) (hy : 1 < y) (x : ℝ) :
    (profile A C y x ≤ profile A C y (x+1) ↔ pivot A C y ≤ x) ∧
    (profile A C y (x+1) ≤ profile A C y x ↔ x ≤ pivot A C y) := by
  have hz : 0 < y - 1 := by linarith
  have hl : 0 < log 2 + log y := add_pos (log_pos (by norm_num)) (log_pos hy)
  have hd : 0 < 2*C*(y-1) := by positivity
  have hp : 0 < A/(2*C*(y-1)) := by positivity
  have hm : 0 < 2 * exp (log 2*x) := by positivity
  have e : (profile A C y (x+1) - profile A C y x) * (2 * exp (log 2*x)) =
      exp ((log 2 + log y)*x) * (2*C*(y-1)) - A := by
    unfold profile
    rw [mul_add,mul_add (log y),mul_one,mul_one,exp_add,exp_add,exp_neg (log 2),
      exp_log (by norm_num : (0:ℝ)<2),exp_log (by linarith : 0 < y),
      neg_mul,exp_neg,add_mul (log 2),exp_add]
    field_simp
    ring
  constructor
  · rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hm,e,sub_nonneg,
        ← div_le_iff₀ hd,← Real.log_le_iff_le_exp hp,pivot,div_le_iff₀ hl,mul_comm x]
  rw [← sub_nonpos, ← mul_le_mul_iff_of_pos_right hm,zero_mul,e,sub_nonpos,
      ← le_div_iff₀ hd,← Real.le_log_iff_exp_le hp,pivot,le_div_iff₀ hl,mul_comm x]

lemma pick_bounds (A C y v : ℝ) :
    pivot A C y < (pick A C y v:ℝ) - v ∧
      (pick A C y v:ℝ) - v ≤ pivot A C y + 1 := by
  unfold pick
  push_cast
  constructor
  · linarith [Int.lt_floor_add_one (pivot A C y + v)]
  linarith [Int.floor_le (pivot A C y + v)]

lemma Phi_eq (A C y v : ℝ) : Phi A C y v = profile A C y ((pick A C y v:ℝ) - v) := by
  unfold Phi pick Int.fract
  push_cast
  congr 1
  ring

theorem Phi_min (ha : 0 < A) (hc : 0 < C) (hy : 1 < y) (v : ℝ) (k : ℤ) :
    Phi A C y v ≤ profile A C y (k-v) := by
  obtain ⟨hl,hr⟩ := pick_bounds A C y v
  rcases le_total (pick A C y v) k with h|h
  · induction k,h using Int.le_induction with
    | base => exact (Phi_eq ..).le
    | succ k hk ih =>
      have hle : (pick A C y v:ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      rw [add_sub_right_comm]
      exact ih.trans ((pivot_step ha hc hy _).1.mpr (by linarith))
  induction k,h using Int.le_induction_down with
  | base => exact (Phi_eq ..).le
  | pred k hk ih =>
    have hle : (k:ℝ) ≤ pick A C y v := by exact_mod_cast hk
    push_cast
    have h := (pivot_step ha hc hy ((k:ℝ) - 1 - v)).2.mpr (by linarith)
    rw [show (k:ℝ)-1-v+1 = k-v by ring] at h
    exact ih.trans h

theorem Phi_periodic (A C y : ℝ) : Function.Periodic (Phi A C y) 1 := by
  intro v
  unfold Phi
  rw [← add_assoc (pivot A C y) v 1, Int.fract_add_one]

theorem Phi_pos (ha : 0 < A) (hc : 0 < C) (y v : ℝ) : 0 < Phi A C y v :=
  profile_pos ha hc y _

lemma pivot_equal (ha : 0 < A) (hc : 0 < C) (hy : 1 < y) :
    profile A C y (pivot A C y) = profile A C y (pivot A C y + 1) :=
  le_antisymm ((pivot_step ha hc hy _).1.mpr le_rfl)
    ((pivot_step ha hc hy _).2.mpr le_rfl)

theorem Phi_continuous (ha : 0 < A) (hc : 0 < C) (hy : 1 < y) :
    Continuous (Phi A C y) := by
  let f := fun x : ℝ => profile A C y (pivot A C y + 1 - x)
  have h : Continuous f := (profile_cont ..).comp (continuous_const.sub continuous_id)
  have he : f 0 = f 1 := by simpa [f] using (pivot_equal ha hc hy).symm
  exact (h.continuousOn.comp_fract'' he).comp (continuous_const.add continuous_id)

private lemma mid_lt {x : ℝ} (hx : x ≠ 0) (v : ℝ) :
    2 * exp (x * (v+1/2)) < exp (x*v) + exp (x*(v+1)) := by
  have he : exp (x/2) ≠ 1 := by rw [Ne,Real.exp_eq_one_iff]; exact div_ne_zero hx (by norm_num)
  have h := mul_pos (exp_pos (x*v)) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
  rw [show x*(v+1/2)=x*v+x/2 by ring, show x*(v+1)=x*v+(x/2+x/2) by ring,
    exp_add,exp_add,exp_add]
  linarith

theorem Phi_nonconstant (ha : 0 < A) (hc : 0 < C) (hy : 1 < y) :
    ∃ v w : ℝ, Phi A C y v < Phi A C y w := by
  let p := pivot A C y
  refine ⟨1/2-p,-p,?_⟩
  change profile A C y (p+1-Int.fract (p+(1/2-p))) <
    profile A C y (p+1-Int.fract (p+-p))
  rw [add_sub_cancel, add_neg_cancel, Int.fract_zero,
    Int.fract_eq_self.mpr (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 < 1),sub_zero,
    show p+1-1/2=p+1/2 by ring]
  have e : profile A C y p = profile A C y (p+1) := pivot_equal ha hc hy
  unfold profile at e ⊢
  linarith [mul_lt_mul_of_pos_left (mid_lt (neg_ne_zero.mpr (Real.log_pos (by norm_num : (1:ℝ)<2)).ne') p) ha,
    mul_lt_mul_of_pos_left (mid_lt (Real.log_pos hy).ne' p) hc]

end Whole.Eight
end
end PartEightProfile

/-! ## EightScales -/
section PartEightScales
/-! The two scales at the endpoint, including the logarithmic correction. -/
noncomputable section
open Real Filter Topology Asymptotics
namespace Whole.Eight

def z (y : ℝ) := 1/y
def c (y : ℝ) := 5 / (2*(y-1))
def R (y T : ℝ) := T/y + c y * log T
def logB (y T : ℝ) := -log 2 * T/y + (2 - log 2*c y)*log T
def B (y T : ℝ) := exp (logB y T)
def eps (T : ℝ) := exp (-T)
def off (y T : ℝ) (j : ℕ) := (j:ℝ) - R y T
def layerScale (j : ℕ) : ℝ := (j:ℝ)^2 * (1/2:ℝ)^j

variable {y v : ℝ}

lemma B_pos (y T : ℝ) : 0 < B y T := exp_pos _
lemma eps_pos (T : ℝ) : 0 < eps T := exp_pos _

lemma B_eq (y : ℝ) {T : ℝ} (ht : 0 < T) :
    B y T = exp (-log 2 * T/y) * T^(2 - log 2*c y) := by
  rw [B,logB,exp_add,rpow_def_of_pos ht,mul_comm (2-log 2*c y)]

lemma Root.pos (hy : Root y) : 0 < y := zero_lt_one.trans hy.1
lemma Root.zpos (hy : Root y) : 0 < z y := one_div_pos.mpr hy.pos
lemma Root.zlt (hy : Root y) : z y < 1 := (div_lt_one hy.pos).mpr hy.1
lemma Root.balance (hy : Root y) : y-1 = log 2 + log y :=
  hy.2.trans (Real.log_mul (by norm_num) hy.pos.ne')
lemma Root.balance_c (hy : Root y) : c y * (log 2 + log y) = 5/2 := by
  rw [← hy.balance,c]
  have h := (sub_pos.mpr hy.1).ne'
  field_simp

lemma Root.small (hy : Root y) : log 2/y < 1/2 := by
  apply (div_lt_iff₀ hy.pos).mpr
  linarith [hy.balance,log_pos hy.1,Real.log_two_lt_d9]

lemma log_div_lim : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero

lemma log_sq_lim : Tendsto (fun x : ℝ => (log x)^2/x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop 2
    (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero

lemma R_lim (hy : Root y) : Tendsto (R y) atTop atTop :=
  ((tendsto_id.atTop_mul_const hy.zpos).atTop_add_atTop
    (tendsto_log_atTop.const_mul_atTop (show 0 < c y from
      div_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hy.1))))).congr'
    (Eventually.of_forall fun T => by simp [R,z,div_eq_mul_inv])

lemma exp_linear_log (a b : ℝ) (ha : a < 0) :
    Tendsto (fun x : ℝ => exp (a*x + b*log x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -(a + b * (log x/x))) atTop (𝓝 (-a)) := by
    simpa using ((log_div_lim.const_mul b).const_add a).neg
  apply (tendsto_exp_neg_atTop_nhds_zero.comp (h.pos_mul_atTop (by linarith) tendsto_id)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,id_eq]
  congr 1
  field_simp

lemma B_lim (hy : Root y) : Tendsto (B y) atTop (𝓝 0) := by
  have h : -log 2/y < 0 := div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by norm_num))) hy.pos
  apply (exp_linear_log _ (2-log 2*c y) h).congr'
  exact Eventually.of_forall fun T => by simp only [B,logB]; congr 1; ring

lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero

lemma eps_pow_B_lim (_hy : Root y) (d : ℝ) (hd : log 2/y < d) :
    Tendsto (fun T => (eps T)^d / B y T) atTop (𝓝 0) := by
  apply (exp_linear_log (log 2/y - d) (log 2*c y - 2) (by linarith)).congr'
  apply Eventually.of_forall
  intro T
  simp only [B,eps,rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← exp_sub,logB]
  congr 1
  ring

lemma eps_B_lim (hy : Root y) : Tendsto (fun T => eps T / B y T) atTop (𝓝 0) := by
  simpa using eps_pow_B_lim hy 1 (by linarith [hy.small])

variable {ι : Type*} {l : Filter ι} {T : ι → ℝ} {j : ι → ℕ}

structure Near (y : ℝ) (l : Filter ι) (T : ι → ℝ) (j : ι → ℕ) (v : ℝ) : Prop where
  top : Tendsto T l atTop
  shift : Tendsto (fun n => off y (T n) (j n)) l (𝓝 v)

lemma Near.ratio (h : Near y l T j v) :
    Tendsto (fun n => (j n:ℝ)/T n) l (𝓝 (z y)) := by
  have a := (log_div_lim.comp h.top).const_mul (c y)
  have b := h.shift.div_atTop h.top
  have he : z y + (c y * 0 + 0) = z y := by ring
  rw [← he]
  apply ((a.add b).const_add (z y)).congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,z,off,R]
  have hn' : T n ≠ 0 := hn.ne'
  rw [div_eq_mul_inv (j n:ℝ),div_eq_mul_inv (log _),div_eq_mul_inv (_ - _),
    div_eq_mul_inv _ y,div_eq_mul_inv _ y]
  linear_combination (-y⁻¹) * (mul_inv_cancel₀ hn')

lemma Near.rank_top (h : Near y l T j v) (hy : Root y) : Tendsto j l atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply (h.ratio.pos_mul_atTop hy.zpos h.top).congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

lemma Near.sq_err (h : Near y l T j v) :
    Tendsto (fun n => ((j n:ℝ)-T n/y)^2 / T n) l (𝓝 0) := by
  have a := (log_sq_lim.comp h.top).const_mul ((c y)^2)
  have b := ((h.shift.pow 2).div_atTop h.top)
  have d := ((log_div_lim.comp h.top).mul h.shift).const_mul (2*c y)
  have e : (c y)^2 * 0 + 0 + 2*c y*(0*v) = 0 := by ring
  rw [← e]
  apply ((a.add b).add d).congr'
  exact Eventually.of_forall fun n => by simp only [off,R,Function.comp_apply]; ring

lemma scale_exact (y : ℝ) (j : ℕ) {T : ℝ} (ht : 0 < T) :
    layerScale j / B y T = ((j:ℝ)/T)^2 * exp (-log 2 * off y T j) := by
  have he : (1/2:ℝ)^j = exp (-(j:ℝ) * log 2) := by
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),one_div,inv_pow]
  have hT : T^2 = exp (2 * log T) := by
    rw [two_mul,exp_add,exp_log ht,pow_two]
  rw [layerScale,he,B,div_pow,hT,mul_div_assoc,div_eq_mul_inv ((j:ℝ)^2),
    mul_assoc,← exp_neg,← exp_add,← exp_sub]
  congr 2
  unfold logB off R
  ring

lemma Near.layer_lim (h : Near y l T j v) :
    Tendsto (fun n => layerScale (j n)/B y (T n)) l (𝓝 ((z y)^2 * exp (-log 2 * v))) := by
  apply ((h.ratio.pow 2).mul (Real.continuous_exp.continuousAt.tendsto.comp (h.shift.const_mul (-log 2)))).congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0)] with n hn
  exact (scale_exact y _ hn).symm

end Whole.Eight
end
end PartEightScales

/-! ## EightStirling -/
section PartEightStirling
/-! Uniform local Stirling estimate at the logarithmically corrected rank.
We keep the signed Taylor remainder between explicit quadratic bounds. -/
noncomputable section
open Real Filter Topology
namespace Whole.Eight

def poisson (T : ℝ) (j : ℕ) := eps T * T^j / j.factorial

def rem (q x : ℝ) := x-q+x*log (q/x)

lemma rem_le {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    -(x-q)^2/q ≤ rem q x ∧ rem q x ≤ 0 := by
  unfold rem
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq hx)) hx.le
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hq)) hx.le
  rw [Real.log_div hq.ne' hx.ne'] at h1 ⊢
  rw [Real.log_div hx.ne' hq.ne'] at h2
  constructor
  · field_simp at h2 ⊢
    linarith [mul_le_mul_of_nonneg_left h2 hx.le]
  field_simp at h1
  linarith

variable {y v : ℝ} {ι : Type*} {l : Filter ι} {T : ι → ℝ} {j : ι → ℕ}

lemma Near.rem_lim (h : Near y l T j v) (hy : Root y) :
    Tendsto (fun n => rem (T n/y) (j n)) l (𝓝 0) := by
  have lo := h.sq_err.const_mul (-y)
  rw [mul_zero] at lo
  have he : ∀ᶠ n in l, 0 < T n/y ∧ 0 < (j n:ℝ) := by
    filter_upwards [h.top.eventually (eventually_gt_atTop 0),
      (h.rank_top hy).eventually (eventually_gt_atTop 0)] with n hn hj
    exact ⟨div_pos hn hy.pos,Nat.cast_pos.mpr hj⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [he] with n hn
    exact le_trans (by simp only [div_div_eq_mul_div]; ring_nf; exact le_rfl)
      (rem_le hn.1 hn.2).1
  exact he.mono fun _ h' => (rem_le h'.1 h'.2).2

lemma poisson_exact (hy : Root y) {T : ℝ} (ht : 0 < T) {j : ℕ} (hj : 0 < j) :
    poisson T j / B y T =
      exp (rem (T/y) j + log y * off y T j) /
        (√(2*((j:ℝ)/T)) * Stirling.stirlingSeq j) := by
  have hy' := hy.pos
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hf : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold poisson eps B Stirling.stirlingSeq
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_div (by positivity) (by positivity),log_div (by positivity) hf.ne',
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_exp]
  rw [log_div (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_sqrt (by positivity),
    log_div hf.ne' (by positivity),log_mul (show √(2*(j:ℝ)) ≠ 0 by positivity) (by positivity),
    log_sqrt (by positivity),log_pow,log_div hj'.ne' (by positivity),log_exp,
    log_mul (by norm_num) (by positivity), log_div hj'.ne' ht.ne',
    log_mul (by norm_num) hj'.ne']
  unfold logB rem off R
  rw [log_div (by positivity) hj'.ne',log_div ht.ne' hy'.ne']
  have hbal : T/y * (y-1-log 2-log y) = 0 := by
    rw [show y-1-log 2-log y = 0 by linarith [hy.balance],mul_zero]
  have hdiv : T/y*y = T := div_mul_cancel₀ _ hy'.ne'
  linear_combination -hbal + hdiv + (log T) * hy.balance_c

lemma Near.poisson_lim (h : Near y l T j v) (hy : Root y) :
    Tendsto (fun n => poisson (T n) (j n) / B y (T n)) l
      (𝓝 (exp (log y * v) / √(2 * π * z y))) := by
  have h1 := (h.rem_lim hy).add (h.shift.const_mul (log y))
  rw [zero_add] at h1
  have h2 := ((h.ratio.const_mul 2).sqrt).mul
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (h.rank_top hy))
  rw [← Real.sqrt_mul (by have := hy.zpos; positivity),
    show 2*z y*π = 2*π*z y by ring] at h2
  apply ((Real.continuous_exp.continuousAt.tendsto.comp h1).div h2
    (by have := hy.zpos; positivity)).congr'
  filter_upwards [h.top.eventually (eventually_gt_atTop 0),
    (h.rank_top hy).eventually (eventually_gt_atTop 0)] with n hn hj
  exact (poisson_exact hy hn hj).symm

end Whole.Eight
end
end PartEightStirling

/-! ## EightIntegral -/
section PartEightIntegral
/-! The cost of raising the exponent is a short initial integral. The
single-crossing property orders these costs above a competing rank. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Whole.Eight
open Transport

def density (j : ℕ) (h : ℝ) := kernel (fun t => P 2 t j) 1 h
def cost (T h : ℝ) (j : ℕ) := ∫ u in Ioc 0 (eps T), density j h u
def W (T h : ℝ) (j : ℕ) := U 2 j (1+eps T) h

variable {h T : ℝ} {j : ℕ}

lemma density_int (hh : 0 < h) (j : ℕ) : Integrable (density j h) ray :=
  rough_kernel_int Nat.prime_two hh.le (Or.inl hh)
    ((baseSum 2).converges j le_rfl hh.le)

lemma exp_gt (T : ℝ) : 1 < 1 + eps T := by linarith [eps_pos T]

lemma cost_plus (T : ℝ) (hh : 0 < h) (j : ℕ) :
    cost T h j + exp (-h*eps T)*W T h j = U 2 j 1 h := by
  have he := eps_pos T
  have ht := exp_gt T
  have h1 : IntegrableOn (density j h) (Ioi 0) := density_int hh j
  have ha : Ioi (eps T) = (fun u : ℝ => eps T + u) '' (Ioi 0) := by
    ext x
    constructor
    · intro hx
      exact ⟨x-eps T,mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hx)),add_sub_cancel ..⟩
    rintro ⟨u,hu,rfl⟩
    exact mem_Ioi.mpr (lt_add_of_pos_right _ (mem_Ioi.mp hu))
  have e : ∫ u in Ioi (eps T), density j h u = exp (-h * eps T)*W T h j := by
    have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt (fun v => eps T + v) 1 (Ioi 0) u :=
      fun u _ => ((hasDerivAt_id' u).const_add (eps T)).hasDerivWithinAt
    have hi : InjOn (fun v => eps T + v) (Ioi 0) := fun _ _ _ _ e => add_left_cancel e
    rw [ha,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
    rw [W,← rough_kernel_lap hh.le (Or.inl hh) ((baseSum 2).converges j ht.le hh.le)]
    unfold lap ray density kernel
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => by simp [add_assoc,mul_add,exp_add,mul_assoc]
  rw [← e,cost,← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h1.mono_set Ioc_subset_Ioi_self) (h1.mono_set (Ioi_subset_Ioi he.le)),
    Ioc_union_Ioi_eq_Ioi he.le]
  exact rough_kernel_lap hh.le (Or.inl hh) ((baseSum 2).converges j le_rfl hh.le)

lemma cost_order (hh : 0 < h) {k : ℕ} (hkj : k < j) (hle : W T h k ≤ W T h j) :
    cost T h k ≤ cost T h j := by
  let g := j-k
  have hg : 0 < g := Nat.sub_pos_of_lt hkj
  have e : g+k = j := Nat.sub_add_cancel hkj.le
  obtain ⟨a,hd⟩ := pure_drop Nat.prime_two hg k
  have ha : 1+eps T < a := by
    have hp : P 2 (1+eps T) k < P 2 (1+eps T) (g+k) := by
      by_contra! hp
      have hw := strict_later Nat.prime_two hg (exp_gt T) hh.le (Or.inl hh) hp
      rw [e] at hw
      exact hle.not_gt hw
    rcases lt_trichotomy (1+eps T) a with h|h|h
    · exact h
    · have h0 := hd.root
      rw [diffAt,gap_add,← h,sub_eq_zero] at h0
      exact (hp.ne h0.symm).elim
    have hn := hd.neg _ h
    rw [diffAt,gap_add,sub_neg] at hn
    exact (hp.not_gt hn).elim
  unfold cost
  apply integral_mono_ae
    ((density_int hh k).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    ((density_int hh j).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have h := hd.pos (1+u) (by linarith [hu.1]) (by linarith [hu.2])
  rw [diffAt,gap_add,e,sub_pos] at h
  exact mul_le_mul_of_nonneg_left h.le (exp_pos _).le

lemma change_ray (T : ℝ) (f : ℝ → ℝ) :
    (∫ u in Ioc 0 (eps T), f u) =
      ∫ u, eps (T+u)*f (eps (T+u)) ∂ray := by
  have e : Ioo 0 (eps T) = (fun u : ℝ => eps (T+u)) '' Ioi 0 := by
    ext x
    constructor
    · intro h
      have h' := Real.log_lt_log h.1 h.2
      rw [eps, log_exp] at h'
      refine ⟨-log x - T,by rw [mem_Ioi]; linarith,?_⟩
      change eps (T+(-log x-T)) = x
      rw [eps,show -(T+(-log x-T)) = log x by ring,exp_log h.1]
    rintro ⟨u,hu,rfl⟩
    exact ⟨eps_pos _, Real.exp_lt_exp.mpr (neg_lt_neg (lt_add_of_pos_right T hu))⟩
  have hi : InjOn (fun u => eps (T+u)) (Ioi 0) := by
    intro x _ y _ h
    exact add_left_cancel (neg_injective (Real.exp_injective h))
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivWithinAt (fun v => eps (T+v))
      (-eps (T+u)) (Ioi 0) u := by
    intro u _
    apply HasDerivAt.hasDerivWithinAt
    simpa [eps] using (((hasDerivAt_id' u).const_add T).neg.exp)
  rw [integral_Ioc_eq_integral_Ioo,e,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  simp only [ray,abs_neg,abs_of_pos (eps_pos _),smul_eq_mul]

end Whole.Eight
end
end PartEightIntegral

/-! ## EightOdd -/
section PartEightOdd
/-! Exact separation by powers of 2, followed by interpolation in the shift.
Three fixed shifts suffice to control the error for arbitrary large shifts. -/
noncomputable section
open Real Filter Topology
namespace Whole.Eight

variable {h v L : ℝ}

lemma u_sum (m i : ℕ) (hh : 0 ≤ h) :
    HasSum ((rough m i).indicator (wt 1 h)) (U m i 1 h) := by
  unfold U mass
  apply Summable.hasSum
  rw [← summable_subtype_iff_indicator]
  exact (baseSum m).converges i le_rfl hh

lemma u_rows (m i : ℕ) (hh : 0 ≤ h) :
    HasSum (fun n : rough m i => wt 1 h n.val) (U m i 1 h) := by
  unfold U mass
  rw [← tsum_subtype]
  exact ((baseSum m).converges i le_rfl hh).hasSum

lemma u_zero (m : ℕ) (h : ℝ) : U m 0 1 h = 1/h := by
  have h1 : 1 ∈ rough m 0 :=
    ⟨⟨one_ne_zero,by simp [rank]⟩,fun _ hp he => (hp.not_dvd_one he).elim⟩
  unfold U mass
  rw [tsum_eq_single 1]
  · simp [h1,wt]
  intro n hn
  exact Set.indicator_of_notMem (fun e => hn (Last.one_of_rank e.1)) _

lemma u_step (j : ℕ) (hh : 0 ≤ h) :
    U 2 (j+1) 1 h = U 3 (j+1) 1 h + (1/2) * U 2 j 1 (h+log 2) := by
  let f := (rough 2 (j+1)).indicator (wt 1 h)
  let g := (rough 3 (j+1)).indicator (wt 1 h)
  have he (n : ℕ) (hn : ¬2 ∣ n) : n ∈ rough 2 (j+1) ↔ n ∈ rough 3 (j+1) := by
    constructor
    · intro e
      refine ⟨e.1,fun p hp hd => ?_⟩
      have hne : p ≠ 2 := fun he' => hn (he' ▸ hd)
      have := hp.two_le
      omega
    exact fun e => ⟨e.1,fun _ hp _ => hp.two_le⟩
  have inj : Function.Injective (fun n : ℕ => 2*n) := fun _ _ e =>
    Nat.mul_left_cancel (by decide : 0 < 2) e
  have hs : HasSum (fun n => f n - g n) ((1/2) * U 2 j 1 (h+log 2)) := by
    rw [← inj.hasSum_iff]
    · have hh' := add_nonneg hh (log_pos (by norm_num : (1:ℝ)<2)).le
      apply ((u_sum 2 j hh').mul_left (1/2)).congr_fun
      intro n
      have h3 : 2*n ∉ rough 3 (j+1) :=
        fun e => (by decide : ¬3 ≤ 2) (e.2 _ Nat.prime_two (Nat.dvd_mul_right ..))
      simp only [Function.comp_apply,f,g,Set.indicator_of_notMem h3,sub_zero]
      by_cases hn : n ∈ rough 2 j
      · rw [Set.indicator_of_mem hn, Set.indicator_of_mem (Last.rough_mul Nat.prime_two le_rfl hn)]
        have h0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.1.1
        simp only [wt,Nat.cast_mul,Nat.cast_ofNat,Real.rpow_neg_one,
          Real.log_mul (by norm_num : (2:ℝ) ≠ 0) h0,mul_inv_rev,← add_assoc]
        ring
      have h2 : 2*n ∉ rough 2 (j+1) := by
        intro h
        have h0 := right_ne_zero_of_mul h.1.1
        have hr := h.1.2
        rw [Last.rank_prime Nat.prime_two h0] at hr
        exact hn ⟨⟨h0,by omega⟩,fun _ hp _ => hp.two_le⟩
      simp [hn,h2]
    intro n hn
    have hnd : ¬2 ∣ n := by rintro ⟨d,e⟩; exact hn ⟨d,e.symm⟩
    by_cases h : n ∈ rough 2 (j+1)
    · simp [f,g,h,(he n hnd).mp h]
    simp [f,g,h,mt (he n hnd).mpr h]
  have e := ((u_sum 2 (j+1) hh).sub (u_sum 3 (j+1) hh)).unique hs
  linarith

def oddDef (i : ℕ) (h : ℝ) := (2:ℝ)^i * (1/2 - U 3 i 1 h)
def arg (h : ℝ) (j i : ℕ) := h + ((j:ℝ)-i)*log 2

theorem finite_split (j : ℕ) (hh : 0 ≤ h) :
    (2:ℝ)^j * (1-U 2 j 1 h) =
      1/2 + ∑ i ∈ Finset.range (j+1), oddDef i (arg h j i) := by
  induction j generalizing h with
  | zero => simp [arg,oddDef,u_zero]; ring
  | succ j ih =>
    rw [u_step j hh,Finset.sum_range_succ,show arg h (j+1) (j+1) = h by simp [arg]]
    have he (i : ℕ) : arg h (j+1) i = arg (h+log 2) j i := by unfold arg; push_cast; ring
    simp_rw [he]
    rw [← add_assoc, ← ih (add_nonneg hh (Real.log_pos (by norm_num : (1:ℝ)<2)).le)]
    unfold oddDef
    rw [pow_succ]
    ring

/- Three equally spaced samples of a reciprocal kernel. -/
private lemma curve_bound (hL : 0 ≤ L) (hv : 0.73 ≤ v) :
    let f := fun u : ℝ => 1/(u+L)
    |f v - f 1 - (v-1)*(f 2 - f 1)| ≤
      3*(1+v)^2*(f 1 - 2*f 2 + f 3) := by
  let D := (1+L)*(2+L)
  have h1 : 0 < 1+L := by linarith
  have h2 : 0 < 2+L := by linarith
  have h3 : 0 < 3+L := by linarith
  have h4 : 0 < v+L := by linarith
  have hD : 0 < D := mul_pos h1 h2
  dsimp only
  rw [show 1/(v+L)-1/(1+L)-(v-1)*(1/(2+L)-1/(1+L)) =
        (v-1)*(v-2)/(D*(v+L)) by unfold D; field_simp; ring,
      show 1/(1+L)-2*(1/(2+L))+1/(3+L)=2/(D*(3+L)) by unfold D; field_simp; ring,
      abs_div, abs_of_pos (mul_pos hD h4), abs_mul]
  have h1' : |v-1| ≤ 1+v := abs_le.mpr (by constructor <;> linarith)
  have h2' : |v-2| ≤ 1+v := abs_le.mpr (by constructor <;> linarith)
  have h3' : |v-1| * |v-2| ≤ (1+v)^2 := by
    rw [sq]
    exact mul_le_mul h1' h2' (abs_nonneg _) (by linarith)
  refine le_trans (div_le_div_of_nonneg_right h3' (by positivity)) ?_
  field_simp
  nlinarith


lemma odd_curve (j : ℕ) (hv : 0.73 ≤ v) :
    |U 3 j 1 v - U 3 j 1 1 - (v-1)*(U 3 j 1 2 - U 3 j 1 1)| ≤
      3*(1+v)^2 * (U 3 j 1 1 - 2 * U 3 j 1 2 + U 3 j 1 3) := by
  have h1 := u_rows 3 j (show (0:ℝ) ≤ 1 by norm_num)
  have h2 := u_rows 3 j (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := u_rows 3 j (show (0:ℝ) ≤ 3 by norm_num)
  have hv' := u_rows 3 j (show 0 ≤ v by linarith)
  have h := (hv'.sub h1).sub ((h2.sub h1).mul_left (v-1))
  have e := (((h1.sub (h2.mul_left 2)).add h3).mul_left (3*(1+v)^2))
  have hh (n : rough 3 j) :
      |wt 1 v n.val - wt 1 1 n.val - (v-1)*(wt 1 2 n.val - wt 1 1 n.val)| ≤
        3*(1+v)^2 * (wt 1 1 n.val - 2*wt 1 2 n.val + wt 1 3 n.val) := by
    have hn := Real.rpow_nonneg (Nat.cast_nonneg n.val) (-(1:ℝ))
    have hd := mul_le_mul_of_nonneg_left (curve_bound (Real.log_natCast_nonneg n.val) hv) hn
    rw [← abs_of_nonneg hn,← abs_mul] at hd
    unfold wt
    convert hd using 1
    · congr 1
      ring
    rw [abs_of_nonneg hn]
    ring
  exact abs_le.mpr ⟨by
    rw [neg_le]
    exact hasSum_le (fun i => neg_le_abs _ |>.trans (hh i)) h.neg e,
    hasSum_le (fun i => le_abs_self _ |>.trans (hh i)) h e⟩

end Whole.Eight
end
end PartEightOdd

/-! ## EightTie -/
section PartEightTie
/-! Whole-layer ties approach the Farhi threshold from above. Every tying
composite rank tends to infinity. -/
noncomputable section
open Real Set Filter Topology
namespace Whole.Eight
open Transport

/-- Endpoint data from the translated Erdős sums theorem. -/
structure Anchor (a : ℝ) : Prop where
  low : 0.73 < a
  high : a < 4
  eq : U 2 1 1 a = 1
  strict (j : ℕ) : 2 ≤ j → U 2 j 1 a < 1
  challenger (v : ℝ) : a < v → ∃ k, 2 ≤ k ∧ U 2 1 1 v < U 2 k 1 v

/-- A composite layer tied with the primes, with no layer above them. -/
structure Tie (t h : ℝ) (j : ℕ) : Prop where
  pos : 0 < h
  rank : 2 ≤ j
  eq : W t h j = W t h 1
  best (k : ℕ) : 2 ≤ k → W t h k ≤ W t h j

variable {a h t s v : ℝ} {j : ℕ}

lemma Anchor.pos (ha : Anchor a) : 0 < a := lt_trans (by norm_num) ha.low

lemma Anchor.below (ha : Anchor a) (hh : a ≤ h) (hj : 2 ≤ j) : U 2 j 1 h < 1 :=
  lt_of_le_of_lt (hasSum_le
    (fun n => wt_decrease n le_rfl ha.pos.le hh (Or.inl ha.pos))
    (u_rows 2 j (ha.pos.le.trans hh)) (u_rows 2 j ha.pos.le)) (ha.strict j hj)

lemma shift (hs : 1 ≤ s) (hh : 0 < h) (hv : h < v) (hj : 2 ≤ j)
    (hle : U 2 1 s h ≤ U 2 j s h) : U 2 1 s v < U 2 j s v := by
  have he : j-1+1 = j := by omega
  simpa only [he] using shift_sign Nat.prime_two (show 0 < j-1 by omega) hs hh hv
    (j:=1) (by simpa only [he] using hle)

lemma Tie.above (ht : Tie t h j) (ha : Anchor a) : a < h := by
  have he := cost_plus t ht.pos j
  rw [ht.eq] at he
  have hle : U 2 1 1 h ≤ U 2 j 1 h := by
    rw [← he,← cost_plus t ht.pos 1]
    exact add_le_add_left (cost_order ht.pos (show 1 < j from ht.rank) ht.eq.ge) _
  have hn : U 2 j 1 a < U 2 1 1 a := (ha.strict j ht.rank).trans_eq ha.eq.symm
  rcases lt_trichotomy a h with hl|rfl|hl
  · exact hl
  · exact (hn.not_ge hle).elim
  · exact (hn.not_gt (shift le_rfl ht.pos hl ht.rank hle)).elim

lemma Tie.upper (ht : Tie t h j) (hv : 0 < v) {k : ℕ} (hk : 2 ≤ k)
    (hle : W t v 1 < W t v k) : h < v := by
  have hn := (ht.best k hk).trans_eq ht.eq
  rcases lt_trichotomy h v with hl|rfl|hl
  · exact hl
  · exact (hle.not_ge hn).elim
  · exact (hn.not_gt (shift (exp_gt t).le hv hl hk hle.le)).elim

variable {ι : Type*} {l : Filter ι} {T H : ι → ℝ} {J : ι → ℕ}

lemma W_cont (ht : Tendsto T l atTop) (hh : Tendsto H l (𝓝 a))
    (ha : 0 < a) (hj : 1 ≤ j) :
    Tendsto (fun i => W (T i) (H i) j) l (𝓝 (U 2 j 1 a)) := by
  have he := (eps_lim.comp ht).const_add 1
  rw [add_zero] at he
  have hp : Tendsto (fun i => (1+eps (T i),H i)) l (𝓝[Ici 1 ×ˢ Ici 0] (1,a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨he.prodMk_nhds hh,?_⟩
    filter_upwards [hh.eventually (lt_mem_nhds ha)] with i hi
    exact ⟨(exp_gt _).le,hi.le⟩
  have hc := (baseSum 2).U_cont (j:=j) le_rfl (Or.inr hj)
  simpa only [Function.comp_def,add_zero,W] using
    (hc (x:=(1,a)) ⟨show (1:ℝ) ≤ 1 from le_rfl,ha.le⟩).tendsto.comp hp

lemma limit_shift (ha : Anchor a) (ht : Tendsto T l atTop)
    (he : ∀ᶠ i in l, Tie (T i) (H i) (J i)) : Tendsto H l (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun u hu => he.mono (fun _ hi => hu.trans (hi.above ha)),?_⟩
  intro w hw
  obtain ⟨v,hv,hvw⟩ := exists_between hw
  obtain ⟨k,hk,hlt⟩ := ha.challenger v hv
  have hp := ha.pos.trans hv
  have hc : Tendsto (fun _ : ι => v) l (𝓝 v) := tendsto_const_nhds
  filter_upwards [he,Filter.Tendsto.eventually_lt
    (W_cont ht hc hp le_rfl) (W_cont ht hc hp (show 1 ≤ k by omega)) hlt] with i hi hle
  exact (hi.upper hp hk hle).trans hvw

lemma limit_rank (ha : Anchor a) (ht : Tendsto T l atTop)
    (he : ∀ᶠ i in l, Tie (T i) (H i) (J i)) : Tendsto J l atTop := by
  have hh := limit_shift ha ht he
  apply tendsto_atTop.2
  intro N
  induction N with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have hlt : U 2 k 1 a < U 2 1 1 a := (ha.strict k hk).trans_eq ha.eq.symm
      have h := Filter.Tendsto.eventually_lt
        (W_cont ht hh ha.pos (show 1 ≤ k by omega)) (W_cont ht hh ha.pos le_rfl) hlt
      filter_upwards [he,h,ih] with i hi hle hki
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hki (fun hk' =>
        hle.ne (hk'.symm ▸ hi.eq : W (T i) (H i) k = _)))
    exact he.mono fun _ hi => by have := hi.rank; omega

lemma limit_window (ha : Anchor a) (ht : Tendsto T l atTop)
    (he : ∀ᶠ i in l, Tie (T i) (H i) (J i)) :
    ∀ᶠ i in l, 0.73 ≤ H i ∧ H i ≤ 4 :=
  (limit_shift ha ht he).eventually (Icc_mem_nhds ha.low ha.high)

end Whole.Eight
end
end PartEightTie

/-! ## EightCrossing -/
section PartEightCrossing
/-! Identify the tie parameter with the minimum over the finite family
of layer crossings. A fixed challenger above the endpoint forces that
minimum to exist for every sufficiently small positive exponent shift. -/
noncomputable section
open Real Filter Set Topology
namespace Whole.Eight

/-- The positive crossing heights from the prime-threshold corollary. -/
def crossings (s : ℝ) : Set ℝ :=
  {h | 0 < h ∧ ∃ (hs : 1 < s) (j : ℕ), 2 ≤ j ∧ j ≤ Whole.J s hs ∧
    P 2 s 1 < P 2 s j ∧ U 2 j s h = U 2 1 s h}

def threshold (s : ℝ) := sInf (crossings s)

variable {a v h t : ℝ} {j k : ℕ}

lemma W_decrease (hh : 0 ≤ h) (hj : Whole.J (1+eps t) (exp_gt t) ≤ j) :
    W t h (j+1) < W t h j := by
  simpa only [W,U,all_rough] using strict_descent (exp_gt t) hh hj

lemma Tie.in_range (he : Tie t h j) : j ≤ Whole.J (1+eps t) (exp_gt t) := by
  by_contra! hh
  obtain _|i := j
  · exact (Nat.not_lt_zero _ hh).elim
  have hd := W_decrease he.pos.le (Nat.le_of_lt_succ hh)
  have hi := he.rank
  rcases eq_or_lt_of_le (show 1 ≤ i by omega) with rfl|hl
  · exact hd.ne he.eq
  exact hd.not_ge (he.best i hl)

lemma Tie.pure (he : Tie t h j) : P 2 (1+eps t) 1 < P 2 (1+eps t) j := by
  have hj := he.rank
  by_contra! hc
  have ee : j-1+1=j := by omega
  have hh := strict_later Nat.prime_two (j:=1) (show 0 < j-1 by omega)
    (exp_gt t) he.pos.le (Or.inl he.pos) (by simpa only [ee] using hc)
  rw [ee] at hh
  exact hh.ne he.eq

lemma Tie.isLeast (he : Tie t h j) : IsLeast (crossings (1+eps t)) h := by
  refine ⟨⟨he.pos,exp_gt t,j,he.rank,he.in_range,he.pure,he.eq⟩,?_⟩
  rintro v ⟨hv,_,k,hk,_,_,heq⟩
  by_contra! hl
  have hh : W t h 1 < W t h k := shift (exp_gt t).le hv hl hk heq.ge
  exact hh.not_ge ((he.best _ hk).trans_eq he.eq)

lemma Tie.height (he : Tie t h j) : threshold (1+eps t) = h := he.isLeast.csInf_eq

lemma Tie.eq_iff (he : Tie t h j) (hk : 2 ≤ k) :
    W t h k = W t h 1 ↔ Tie t h k := by
  refine ⟨fun e => ⟨he.pos,hk,e,?_⟩,fun h => h.eq⟩
  exact fun i hi => (he.best i hi).trans_eq (he.eq.trans e.symm)

lemma W_on (t : ℝ) (ha : 0 < a) (v : ℝ) (hj : 1 ≤ j) :
    ContinuousOn (fun h => W t h j) (Icc a v) := by
  have hc := (baseSum 2).U_cont (j:=j) le_rfl (Or.inr hj)
  have hm : MapsTo (fun h : ℝ => (1+eps t,h)) (Icc a v) (Ici 1 ×ˢ Ici 0) :=
    fun _ h => ⟨(exp_gt t).le,ha.le.trans h.1⟩
  simpa only [W,Function.comp_def,add_zero] using hc.comp
    (show ContinuousOn (fun h : ℝ => (1+eps t,h)) (Icc a v) by fun_prop) hm

lemma Anchor.prime_wins (ha : Anchor a) (t : ℝ) (hj : 2 ≤ j) : W t a j < W t a 1 := by
  by_contra! h
  have e := cost_order ha.pos (show 1 < j from hj) h
  have hh : U 2 1 1 a ≤ U 2 j 1 a := by
    rw [← cost_plus t ha.pos 1,← cost_plus t ha.pos j]
    exact add_le_add e (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  exact (ha.strict j hj).not_ge (ha.eq.ge.trans hh)

lemma W_max (hh : 0 ≤ h) {N : ℕ} (hn : Whole.J (1+eps t) (exp_gt t) ≤ N)
    (hN : 2 ≤ N) (hk : 2 ≤ k) :
    ∃ j ∈ Finset.Icc 2 N, W t h k ≤ W t h j := by
  rcases le_total k N with hl|hl
  · exact ⟨k,Finset.mem_Icc.mpr ⟨hk,hl⟩,le_rfl⟩
  refine ⟨N,Finset.mem_Icc.mpr ⟨hN,le_rfl⟩,?_⟩
  clear hk
  induction k,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (W_decrease hh (hn.trans h)).le.trans ih

theorem tie_at (ha : Anchor a) (hv : a < v) (hk : 2 ≤ k) (hl : W t v 1 < W t v k) :
    ∃ h j, Tie t h j := by
  let N := max k (Whole.J (1+eps t) (exp_gt t))
  let S := Finset.Icc 2 N
  have hkS : k ∈ S := Finset.mem_Icc.mpr ⟨hk,le_max_left ..⟩
  have hn : S.Nonempty := ⟨k,hkS⟩
  let f (u : ℝ) := S.sup' hn (W t u) - W t u 1
  have hf : ContinuousOn f (Icc a v) := by
    refine ContinuousOn.sub ?_ (W_on t ha.pos v le_rfl)
    exact ContinuousOn.finset_sup'_apply (f:=fun j h => W t h j) hn
      (fun j hj => W_on t ha.pos v ((show 1 ≤ 2 by decide).trans (Finset.mem_Icc.mp hj).1))
  have h₁ : f a ≤ 0 := by
    refine sub_nonpos.mpr (Finset.sup'_le hn _ (fun j hj => ?_))
    exact (ha.prime_wins t (Finset.mem_Icc.mp hj).1).le
  have h₂ : 0 ≤ f v := sub_nonneg.mpr (hl.le.trans (Finset.le_sup' _ hkS))
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc hv.le hf ⟨h₁,h₂⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup' hn (W t h)
  have hp := ha.pos.trans_le hh.1
  refine ⟨h,j,hp,(Finset.mem_Icc.mp hj).1,hj'.symm.trans (sub_eq_zero.mp he),?_⟩
  intro i hi
  obtain ⟨b,hb,hle⟩ := W_max (t:=t) hp.le (le_max_right k _)
    (hk.trans (le_max_left ..)) hi
  exact hle.trans ((Finset.le_sup' (W t h) hb).trans_eq hj')

theorem tie_exists (ha : Anchor a) :
    ∀ᶠ t in atTop, ∃ j, Tie t (threshold (1+eps t)) j := by
  obtain ⟨k,hk,hgt⟩ := ha.challenger (a+1) (by linarith)
  have h := W_cont (T:=fun x : ℝ => x) tendsto_id
    (tendsto_const_nhds (x:=a+1)) (show 0 < a+1 by linarith [ha.pos]) (show 1 ≤ k by omega)
  have h1 := W_cont (T:=fun x : ℝ => x) tendsto_id
    (tendsto_const_nhds (x:=a+1)) (show 0 < a+1 by linarith [ha.pos]) le_rfl
  filter_upwards [h1.eventually_lt h hgt] with t ht
  obtain ⟨h,j,he⟩ := tie_at ha (by linarith : a < a+1) hk ht
  exact ⟨j,by rw [he.height]; exact he⟩

end Whole.Eight
end
end PartEightCrossing

/-! ## EightConvolution -/
section PartEightConvolution
/-! Remove the exponential of the first coefficient. Each geometric factor
then has nonnegative Taylor coefficients. This avoids a uniform complex
disk estimate for the prime alphabet starting at 2. -/
noncomputable section
open Real Filter Topology Finset
namespace Whole.Eight
open Transport

def cv (f g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i * g (n-i)
def ex (a : ℝ) (n : ℕ) := a^n / n.factorial
def gm (a : ℝ) (n : ℕ) := a^n
def res (f : ℕ → ℝ) := cv (ex (-(f 1))) f

lemma cv_zero (f g : ℕ → ℝ) : cv f g 0 = f 0*g 0 := by simp [cv]

lemma cv_comm (f g : ℕ → ℝ) : cv f g = cv g f := by
  funext n
  unfold cv
  rw [← sum_range_reflect (fun i => f i * g (n-i))]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm]

lemma cv_succ (f g : ℕ → ℝ) (n : ℕ) :
    cv f g (n+1) = cv (fun k => f (k+1)) g n + f 0*g (n+1) := by
  unfold cv
  rw [sum_range_succ']
  simp

lemma cv_add (f g h : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    cv (fun i => f i+a*g i) h n = cv f h n + a*cv g h n := by
  simp [cv,add_mul,mul_assoc,sum_add_distrib,mul_sum]

lemma cv_assoc (f g h : ℕ → ℝ) : cv (cv f g) h = cv f (cv g h) := by
  funext n
  induction n generalizing f with
  | zero => simp [cv_zero,mul_assoc]
  | succ n ih =>
    rw [cv_succ,cv_succ f (cv g h),cv_zero,cv_succ g h]
    simp_rw [cv_succ f g]
    rw [cv_add,ih]
    ring

lemma cv_nonneg {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (n : ℕ) : 0 ≤ cv f g n := sum_nonneg (fun i _ => mul_nonneg (hf i) (hg _))

lemma cv_geo (a : ℝ) (f : ℕ → ℝ) : cv (gm a) f = geo a f := by
  funext n
  induction n with
  | zero => simp [cv_zero,gm,geo]
  | succ n ih =>
    rw [cv_succ,geo,← ih]
    simp [cv,gm,pow_succ',mul_assoc,mul_sum,add_comm]

lemma cv_ex (a b : ℝ) : cv (ex a) (ex b) = ex (a+b) := by
  funext n
  rw [cv,ex,add_pow,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  unfold ex
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h0 (k : ℕ) : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have := h0 n
  have := h0 i
  have := h0 (n-i)
  field_simp

lemma cv_unit (f : ℕ → ℝ) : cv (ex 0) f = f := by
  funext n
  rw [cv,sum_eq_single 0]
  · simp [ex]
  · intro i _ hi; simp [ex,zero_pow hi]
  simp

lemma cv_recover (f : ℕ → ℝ) : cv (res f) (ex (f 1)) = f := by
  rw [cv_comm,res,← cv_assoc,cv_ex,add_neg_cancel,cv_unit]

private lemma gm_pos {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ cv (ex (-a)) (gm a) i := by
  rw [cv_comm,cv_geo]
  have h (n : ℕ) : 0 ≤ geo a (ex (-a)) n ∧ ex (-a) n ≤ geo a (ex (-a)) n := by
    induction n with
    | zero => simp [geo,ex]
    | succ n ih =>
      rw [geo]
      have hb := mul_nonneg ha ih.1
      refine ⟨?_,le_add_of_nonneg_right hb⟩
      rcases le_total ((-a)^n) 0 with hneg|hpos
      · have h : 0 ≤ (-a)^(n+1) := by rw [pow_succ]; exact mul_nonneg_of_nonpos_of_nonpos hneg (by linarith)
        exact add_nonneg (div_nonneg h (by positivity)) hb
      have h' : -(ex (-a) (n+1)) ≤ a*ex (-a) n := by
        unfold ex
        rw [← neg_div, pow_succ',neg_mul,neg_neg,Nat.factorial_succ,Nat.cast_mul,
          Nat.cast_add,Nat.cast_one,← mul_div_assoc]
        apply div_le_div_of_nonneg_left (mul_nonneg ha hpos) (by positivity)
        exact le_mul_of_one_le_left (by positivity) (by simp)
      exact neg_le_iff_add_nonneg'.mp (h'.trans (mul_le_mul_of_nonneg_left ih.2 ha))
  exact (h i).1

lemma finite_res_pos (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x) :
    ∀ i, 0 ≤ res (coeff xs) i := by
  induction xs with
  | nil =>
    rw [res,show coeff [] 1 = 0 by simp [coeff,unitSeq], neg_zero,cv_unit]
    exact coeff_nonneg _ hx
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, 0 < y := fun y h => hx y (by simp [h])
    have h1 : coeff (x::xs) 1 = coeff xs 1 + x := by simp [coeff,geo]
    have he : res (coeff (x::xs)) = cv (res (coeff xs)) (cv (ex (-x)) (gm x)) := by
      rw [res,h1,neg_add,← cv_ex,coeff,← cv_geo,cv_assoc,cv_comm (gm x),
        ← cv_assoc (ex (-x)), cv_comm (ex (-x)) (coeff xs),cv_assoc (coeff xs),← cv_assoc,res]
    rw [he]
    exact cv_nonneg (ih ht) (gm_pos (hx x (by simp)).le)

lemma res_nn {f : ℕ → ℝ} (hf : CoeffLimit f) (i : ℕ) : 0 ≤ res f i := by
  obtain ⟨xs,_,hx,ht⟩ := hf
  have h : Tendsto (fun n => res (coeff (xs n)) i) atTop (𝓝 (res f i)) := by
    unfold res cv ex
    apply tendsto_finset_sum
    intro k _
    exact (((ht 1).neg.pow k).div_const _).mul (ht _)
  exact ge_of_tendsto' h (fun n => finite_res_pos _ (fun x e => (hx n x e).1) i)

lemma ex_sum (a : ℝ) : HasSum (ex a) (exp a) := by
  have h : ∑' i, ex a i = exp a := by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]; rfl
  have hs : Summable (ex a) := by
    by_contra hn
    exact (exp_pos a).ne (by rw [← h,tsum_eq_zero_of_not_summable hn])
  exact h ▸ hs.hasSum

lemma res_sum {f : ℕ → ℝ} {x s : ℝ} (hs : HasSum (fun i => f i * x^i) s) :
    HasSum (fun i => res f i * x^i) (exp (-(f 1)*x) * s) := by
  have he := ex_sum (-(f 1)*x)
  have h := hasSum_sum_range_mul_of_summable_norm he.summable.norm hs.summable.norm
  rw [he.tsum_eq,hs.tsum_eq] at h
  apply h.congr_fun
  intro n
  rw [res,cv,sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [ex,ex,mul_pow]
  have hx : x^k * x^(n-k) = x^n := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  conv_lhs => rw [← hx]
  ring

end Whole.Eight
end
end PartEightConvolution

/-! ## EightEuler -/
section PartEightEuler
/-! The regular factor of the Euler product on the real unit interval.
Here x is the series parameter and t is the exponent minus one. -/
noncomputable section
open Real Filter Topology Set
namespace Whole.Eight

open Whole.Small.Six

def loss (x t : ℝ) (p : ℕ) : ℝ := if p.Prime then
  -log (1-x*Whole.Small.Six.y p t) - x*Whole.Small.Six.y p t else 0

def E (x t : ℝ) := ∑' p : ℕ, loss x t p
def D (x : ℝ) := exp (E x 0 - x*E 1 0)
def dFactor (x : ℝ) (p : ℕ) :=
  if p.Prime then (1-1/(p:ℝ))^x / (1-x/p) else 1

def maj (p : ℕ) := 2*(p:ℝ)^(-(2:ℝ))
def cap := ∑' p, maj p

variable {x t : ℝ} {p : ℕ}

lemma maj_sum : Summable maj :=
  (Real.summable_nat_rpow.mpr (show -(2:ℝ) < -1 by norm_num)).mul_left 2

lemma q_le (hp : p.Prime) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    0 ≤ x*Whole.Small.Six.y p t ∧ x*Whole.Small.Six.y p t ≤ 1/(p:ℝ) ∧ 1/(p:ℝ) ≤ 1/2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hn : 0 ≤ Whole.Small.Six.y p t := Real.rpow_nonneg (by positivity) _
  refine ⟨mul_nonneg hx.1 hn,(mul_le_of_le_one_left hn hx.2).trans ?_,
    one_div_le_one_div_of_le (by norm_num) hp'⟩
  rw [one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

lemma loss_bound (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) (p : ℕ) :
    0 ≤ loss x t p ∧ loss x t p ≤ maj p := by
  by_cases hp : p.Prime
  · rw [loss,if_pos hp]
    obtain ⟨h0,hq,hp'⟩ := q_le hp hx ht
    have h1 : 0 < 1-x*Whole.Small.Six.y p t := by linarith
    have h2 := log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [log_inv] at h2
    refine ⟨by linarith [log_le_sub_one_of_pos h1],?_⟩
    have ha : -log (1-x*Whole.Small.Six.y p t)-x*Whole.Small.Six.y p t ≤ 2*(x*Whole.Small.Six.y p t)^2 := by
      apply (sub_le_sub_right h2 (x*Whole.Small.Six.y p t)).trans
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (x*Whole.Small.Six.y p t)) (show 0 ≤ 1-2*(x*Whole.Small.Six.y p t) by linarith)]
    refine ha.trans ?_
    unfold maj
    rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two,← inv_pow,← one_div]
    gcongr
  rw [loss,if_neg hp]
  exact ⟨le_rfl, by unfold maj; positivity⟩

lemma loss_sum (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    HasSum (loss x t) (E x t) :=
  (Summable.of_nonneg_of_le (fun p => (loss_bound hx ht p).1)
    (fun p => (loss_bound hx ht p).2) maj_sum).hasSum

lemma E_le (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) : E x t ≤ cap :=
  hasSum_le (fun p => (loss_bound hx ht p).2) (loss_sum hx ht) maj_sum.hasSum

lemma E_lim (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun T => E x (eps T)) atTop (𝓝 (E x 0)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun T => loss x (eps T)) (g := loss x 0) maj_sum ?_ ?_
  · intro p
    by_cases hp : p.Prime
    · have hq : 0 < 1 - x * Whole.Small.Six.y p 0 := by
        obtain ⟨_,h1,h2⟩ := q_le hp hx le_rfl
        linarith
      have h : ContinuousAt (fun t => x*Whole.Small.Six.y p t) 0 := by
        have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        unfold Whole.Small.Six.y
        fun_prop (disch := exact hp')
      simp only [loss,if_pos hp]
      have hu := h.tendsto.comp eps_lim
      exact (((hu.const_sub 1).log hq.ne').neg).sub hu
    simp [loss,hp]
  refine Eventually.of_forall fun T p => ?_
  obtain ⟨hl,hh⟩ := loss_bound hx (eps_pos T).le p
  exact (Real.norm_of_nonneg hl).trans_le hh

lemma D_pos (x : ℝ) : 0 < D x := exp_pos _

theorem D_product (hx : x ∈ Icc (0:ℝ) 1) : HasProd (dFactor x) (D x) := by
  have h := (loss_sum hx le_rfl).sub ((loss_sum (by norm_num : (1:ℝ) ∈ Icc 0 1) le_rfl).mul_left x)
  apply h.rexp.congr_fun
  intro p
  by_cases hp : p.Prime
  · have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ha : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr (by linarith))
    have hb : 0 < 1-x/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr (by linarith [hx.2]))
    simp only [dFactor,loss,hp,if_true,Function.comp_apply,Whole.Small.Six.y,add_zero,
      Real.rpow_neg_one,← div_eq_mul_inv]
    rw [Real.rpow_def_of_pos ha,← exp_log hb,← exp_sub]
    congr 1
    simp only [log_exp,div_eq_mul_inv]
    ring
  simp [loss,dFactor,hp]

lemma rough_prime_iff (p : ℕ) : p ∈ rough 2 1 ↔ p.Prime := by
  constructor
  · intro h
    obtain ⟨q,d,hq,e,hd⟩ := Last.split_rank h.1
    rwa [e,Last.one_of_rank hd,mul_one]
  exact fun hp => ⟨⟨hp.ne_zero,by simp [rank, Nat.primeFactorsList_prime hp]⟩,fun _ hq _ => hq.two_le⟩

lemma E_eq (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    E x t = log (S 2 x t) - x * P 2 (1+t) 1 := by
  have hs := (logS_sum 2 hx ht).sub ((raw_sum 2 1 (show 1 < 1+t by linarith)).mul_left x)
  apply (loss_sum hx ht.le).unique
  apply hs.congr_fun
  intro p
  by_cases hp : p.Prime
  · simp [loss,hp,logAtom,atom,hp.two_le,raw,(rough_prime_iff p).mpr hp,Whole.Small.Six.y]
  simp [loss,hp,logAtom,atom,raw,mt (rough_prime_iff p).mp hp]

theorem residual_sum (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    HasSum (fun i => res (P 2 (1+t)) i * x^i) (exp (E x t)) := by
  rw [E_eq hx ht,exp_sub,exp_log (S_pos _ hx ht)]
  simpa only [neg_mul,mul_neg,exp_neg,div_eq_mul_inv,mul_comm] using res_sum (S_series 2 hx ht)

lemma residual_bound (ht : 0 < t) (i : ℕ) :
    0 ≤ res (P 2 (1+t)) i ∧ res (P 2 (1+t)) i ≤ exp cap := by
  have hx : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have hn := res_nn (P_limit (m:=2) (show 1 < 1+t by linarith))
  have h := residual_sum hx ht
  simp only [one_pow,mul_one] at h
  exact ⟨hn _,(show res (P 2 (1+t)) i ≤ exp (E 1 t) from (h.summable.le_tsum i (fun _ _ => hn _)).trans_eq h.tsum_eq).trans (exp_le_exp.mpr (E_le hx ht.le))⟩

def primeMass (T : ℝ) := P 2 (1+eps T) 1

theorem primeMass_lim :
    Tendsto (fun T => primeMass T - T) atTop (𝓝 (-E 1 0)) := by
  have hx : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have hl : Tendsto (fun T => log (Zeta.Z (eps T))) atTop (𝓝 0) := by
    have hh : ∀ᶠ T in atTop, eps T ∈ Ioc (0:ℝ) 1 :=
      (eps_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun T ht => ⟨eps_pos _,ht.le⟩
    exact squeeze_zero' (hh.mono fun _ h => (Zeta.log_bounds h).1)
      (hh.mono fun _ h => (Zeta.log_bounds h).2.1) eps_lim
  have h := hl.sub (E_lim hx)
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards [eps_lim.eventually (gt_mem_nhds zero_lt_one)] with T hT
  have h' : eps T ∈ Ioc (0:ℝ) 1 := ⟨eps_pos _,hT.le⟩
  rw [E_eq hx h'.1, Zeta.log_pos_axis h', ← S_two h'.1,
    Real.log_mul h'.1.ne' (S_pos _ hx h'.1).ne',eps,log_exp,primeMass,eps]
  ring

end Whole.Eight
end
end PartEightEuler

/-! ## EightExtraction -/
section PartEightExtraction
/-! Extraction at a moving rank uses the falling factorials as multipliers
on the nonnegative residual series. -/
noncomputable section
open Real Filter Topology Set
namespace Whole.Eight

def mult (a : ℝ) (j i : ℕ) : ℝ := j.descFactorial i / a^i
def poly (T : ℝ) (j : ℕ) := P 2 (1+eps T) j * j.factorial / (primeMass T)^j
def ratioCoeff (T : ℝ) (j : ℕ) := P 2 (1+eps T) j * j.factorial / T^j

lemma mass_pos (T : ℝ) : 0 < primeMass T :=
  P_pos (by linarith [eps_pos T]) _

lemma mult_nonneg {a : ℝ} (ha : 0 < a) (j i : ℕ) : 0 ≤ mult a j i := by unfold mult; positivity

lemma mult_upper {a : ℝ} (ha : 0 < a) (j i : ℕ) : mult a j i ≤ ((j:ℝ)/a)^i := by
  rw [mult,div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow j i) (by positivity)

theorem poly_sum (T : ℝ) (j : ℕ) :
    HasSum (fun i => res (P 2 (1+eps T)) i * mult (primeMass T) j i) (poly T j) := by
  let f := P 2 (1+eps T)
  have hs : poly T j = ∑ i ∈ Finset.range (j+1), res f i * mult (primeMass T) j i := by
    change f j * (j.factorial:ℝ)/(primeMass T)^j = _
    conv_lhs => arg 1; arg 1; rw [← cv_recover f]
    rw [cv,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have e : ((j-i).factorial:ℝ) * (j.descFactorial i : ℝ) = j.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial h
    have h0 : 0 < ((j-i).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have ha := mass_pos T
    have hp : primeMass T ^ (j-i) * primeMass T ^ i = primeMass T ^ j := by
      rw [← pow_add,Nat.sub_add_cancel h]
    rw [ex, show f 1 = primeMass T from rfl,mult,← e,← hp]
    field_simp
  rw [hs]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  have h : j < i := by simp at hi; omega
  simp [mult,Nat.descFactorial_eq_zero_iff_lt.mpr h]

lemma poly_le (T : ℝ) (j : ℕ) {θ : ℝ} (hp : 0 < θ) (hu : θ < 1)
    (h : (j:ℝ)/primeMass T ≤ θ) :
    poly T j ≤ exp cap * (1-θ)⁻¹ := by
  refine hasSum_le (fun i => ?_) (poly_sum T j)
    ((hasSum_geometric_of_lt_one hp.le hu).mul_left (exp cap))
  exact mul_le_mul (residual_bound (eps_pos T) i).2
    ((mult_upper (mass_pos T) j i).trans (pow_le_pow_left₀
      (div_nonneg (Nat.cast_nonneg _) (mass_pos T).le) h _))
    (mult_nonneg (mass_pos T) _ _) (exp_pos _).le

variable {ι : Type*} {l : Filter ι} {T a : ι → ℝ} {j : ι → ℕ} {x : ℝ}

lemma mult_lim (ha : Tendsto a l atTop) (hj : Tendsto j l atTop)
    (hr : Tendsto (fun n => (j n:ℝ) / a n) l (𝓝 x)) (i : ℕ) :
    Tendsto (fun n => mult (a n) (j n) i) l (𝓝 (x^i)) := by
  induction i with
  | zero => simpa [mult] using (tendsto_const_nhds (f:=l) (x:=(1:ℝ)))
  | succ i ih =>
    have h := (hr.sub (ha.const_div_atTop i)).mul ih
    rw [sub_zero,← pow_succ'] at h
    apply h.congr'
    filter_upwards [hj.eventually (eventually_ge_atTop i)] with n hn
    simp only [mult,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn,pow_succ']
    ring

lemma primeMass_ratio : Tendsto (fun T => primeMass T/T) atTop (𝓝 1) := by
  have h := (primeMass_lim.div_atTop tendsto_id).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  simp [sub_div,ht.ne']

lemma primeMass_top : Tendsto primeMass atTop atTop := by
  apply (primeMass_ratio.pos_mul_atTop zero_lt_one tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact div_mul_cancel₀ _ ht.ne'

lemma ratio_mass (ht : Tendsto T l atTop)
    (hr : Tendsto (fun n => (j n:ℝ)/T n) l (𝓝 x)) :
    Tendsto (fun n => (j n:ℝ)/primeMass (T n)) l (𝓝 x) := by
  have h := hr.div (primeMass_ratio.comp ht) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

lemma poly_lim (ht : Tendsto T l atTop) (hj : Tendsto j l atTop)
    (hr : Tendsto (fun n => (j n:ℝ) / T n) l (𝓝 x)) (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => poly (T n) (j n)) l (𝓝 (exp (E x 0))) := by
  obtain ⟨θ,hxθ,hθ⟩ := exists_between hx.2
  have hx' : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hx
  let F (n : ι) (i : ℕ) := res (P 2 (1+eps (T n))) i *
    (mult (primeMass (T n)) (j n) i - x^i)
  have he (n : ι) : ∑' i, F n i = poly (T n) (j n) - exp (E x (eps (T n))) := by
    have h := (poly_sum (T n) (j n)).sub (residual_sum hx' (eps_pos (T n)))
    exact (h.congr_fun (g := F n) fun i => by simp only [F,mul_sub]).tsum_eq
  have ha := ratio_mass ht hr
  have hb (n : ι) (i : ℕ) : ‖F n i‖ ≤ exp cap * |mult (primeMass (T n)) (j n) i - x^i| := by
    unfold F; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (residual_bound (eps_pos _) i).1]
    exact mul_le_mul_of_nonneg_right (residual_bound (eps_pos _) i).2 (abs_nonneg _)
  have h : Tendsto (fun n => ∑' i, F n i) l (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (hx.1.trans hxθ).le hθ).mul_left (exp cap)) ?_ ?_
    · intro i
      have hi := mult_lim (primeMass_top.comp ht) hj ha i
      have h0 := ((hi.sub_const (x^i)).abs.const_mul (exp cap))
      simp only [sub_self,abs_zero,mul_zero] at h0
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n i) h0)
    filter_upwards [ha.eventually (gt_mem_nhds hxθ)] with n hn
    intro i
    have h1 := mult_nonneg (mass_pos (T n)) (j n) i
    have h2 := (mult_upper (mass_pos (T n)) (j n) i).trans
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (mass_pos _).le) hn.le i)
    have h3 := pow_le_pow_left₀ hx.1.le hxθ.le i
    have h4 := pow_nonneg hx.1.le i
    exact (hb n i).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr (by constructor <;> linarith)) (exp_pos _).le)
  simp only [he,tsum_zero] at h
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h.add ((E_lim hx').comp ht).rexp

lemma ratio_log {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (j : ℕ) :
    ((j:ℝ)/u)*(u-w) ≤ (j:ℝ)*log (u/w) ∧
      (j:ℝ)*log (u/w) ≤ ((j:ℝ)/w)*(u-w) := by
  have h1 := log_le_sub_one_of_pos (div_pos hu hw)
  have h2 := log_le_sub_one_of_pos (div_pos hw hu)
  rw [← inv_div,log_inv,inv_div] at h2
  constructor
  · rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [sub_div,div_self hu.ne'];linarith)
      (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [sub_div,div_self hw.ne'];linarith)
    (Nat.cast_nonneg _)

lemma pow_ratio_lim {b : ℝ}
    (ht : Tendsto T l atTop) (hu : Tendsto (fun n => a n - T n) l (𝓝 b))
    (hr : Tendsto (fun n => (j n:ℝ)/T n) l (𝓝 x))
    (hr' : Tendsto (fun n => (j n:ℝ)/a n) l (𝓝 x))
    (ha : ∀ᶠ n in l, 0 < a n) :
    Tendsto (fun n => (a n / T n) ^ j n) l (𝓝 (exp (x*b))) := by
  have he := ha.and (ht.eventually (eventually_gt_atTop 0))
  have h : Tendsto (fun n => (j n:ℝ)*log (a n/T n)) l (𝓝 (x*b)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr'.mul hu) (hr.mul hu)
      (he.mono fun _ hn => (ratio_log hn.1 hn.2 _).1)
      (he.mono fun _ hn => (ratio_log hn.1 hn.2 _).2)
  apply h.rexp.congr'
  filter_upwards [he] with n hn
  rw [exp_nat_mul,exp_log (div_pos hn.1 hn.2)]

lemma ratioCoeff_eq (T : ℝ) (j : ℕ) :
    ratioCoeff T j = poly T j * (primeMass T/T)^j := by
  unfold ratioCoeff poly
  rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero j (mass_pos T).ne')]

theorem coefficient_limit (ht : Tendsto T l atTop) (hj : Tendsto j l atTop)
    (hr : Tendsto (fun n => (j n:ℝ)/T n) l (𝓝 x)) (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => ratioCoeff (T n) (j n)) l (𝓝 (D x)) := by
  have h := (poly_lim ht hj hr hx).mul (pow_ratio_lim ht (primeMass_lim.comp ht) hr
    (ratio_mass ht hr) (Eventually.of_forall fun n => mass_pos _))
  rw [← exp_add,mul_neg,← sub_eq_add_neg] at h
  exact h.congr' (Eventually.of_forall fun n => (ratioCoeff_eq _ _).symm)

end Whole.Eight
end
end PartEightExtraction

/-! ## EightExposure -/
section PartEightExposure
/-! Dominated convergence for the initial integral, uniformly along every
sequence with j/T → x ∈ (0,1). -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Whole.Eight
open Transport

def scaledDens (T h : ℝ) (j : ℕ) (u : ℝ) :=
  eps (T+u) * density j h (eps (T+u)) / poisson T j

lemma scaledDens_cont (T h : ℝ) (j : ℕ) : Continuous (scaledDens T h j) := by
  have hp : Continuous (fun u => P 2 (1+eps (T+u)) j) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    obtain ⟨d,hd,_⟩ := P_deriv 2 j (exp_gt (T+u))
    exact hd.continuousAt.comp (f := fun a => 1+eps (T+a)) (by unfold eps; fun_prop)
  unfold scaledDens density kernel
  exact (Continuous.mul (by unfold eps; fun_prop)
    (Continuous.mul (by unfold eps; fun_prop) hp)).div_const _

lemma scaledDens_integral (T h : ℝ) (j : ℕ) :
    (∫ u, scaledDens T h j u ∂ray) = cost T h j / poisson T j := by
  unfold scaledDens cost
  rw [change_ray,integral_div]

lemma scaledDens_eq (T h u : ℝ) (j : ℕ) :
    scaledDens T h j u =
      (exp (-u) * exp (-h*eps (T+u))) * poly (T+u) j * (primeMass (T+u)/T)^j := by
  have ha := mass_pos (T+u)
  have hf : 0 < (j.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have he : eps (T+u) = eps T * exp (-u) := by rw [eps,neg_add,exp_add,eps]
  unfold scaledDens density kernel poisson
  rw [mul_assoc _ (poly _ _) _, poly, div_pow, ← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero j ha.ne')]
  have ht := eps_pos T
  rw [he]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

variable {x θ u T h : ℝ} {j : ℕ}

lemma scaledDens_bound (ht : 0 < T) (hh : 0 ≤ h) (hu : 0 < u)
    (hp : 0 < θ) (hlt : θ < 1)
    (hr : (j:ℝ)/T ≤ θ) (hr' : (j:ℝ)/primeMass (T+u) ≤ θ)
    (ha : primeMass (T+u) - (T+u) ≤ 1) :
    ‖scaledDens T h j u‖ ≤ (exp cap * (1-θ)⁻¹ * exp θ) * exp ((θ-1)*u) := by
  have hq := mass_pos (T+u)
  have hn : 0 ≤ poly (T+u) j := by
    have hpos := P_pos (m := 2) (exp_gt (T+u)) j
    unfold poly
    positivity
  have hpow : (primeMass (T+u)/T)^j ≤ exp (θ*(u+1)) := by
    have h := (ratio_log hq ht j).2.trans
      ((mul_le_mul_of_nonneg_left (show primeMass (T+u)-T ≤ u+1 by linarith)
        (show (0:ℝ) ≤ (j:ℝ)/T by positivity)).trans
        (mul_le_mul_of_nonneg_right hr (by linarith)))
    simpa only [exp_nat_mul,exp_log (div_pos hq ht)] using Real.exp_le_exp.mpr h
  have hneg : exp (-h*eps (T+u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (eps_pos _).le)
  rw [scaledDens_eq,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hneg (exp_pos _).le)
    (poly_le _ _ hp hlt hr') hn (by positivity)) hpow (by positivity)
      (by have := sub_pos.mpr hlt; positivity)).trans_eq ?_
  rw [mul_one,mul_comm (exp (-u)),mul_assoc,← exp_add,
    mul_assoc (exp cap * (1-θ)⁻¹),← exp_add]
  congr 2
  ring

variable {ι : Type*} {l : Filter ι} {S H : ι → ℝ} {J : ι → ℕ}

lemma shift_ratio (ht : Tendsto S l atTop)
    (hr : Tendsto (fun n => (J n:ℝ)/S n) l (𝓝 x)) (u : ℝ) :
    Tendsto (fun n => (J n:ℝ)/(S n + u)) l (𝓝 x) := by
  have h := hr.div ((ht.const_div_atTop u).const_add 1) (by norm_num)
  rw [add_zero,div_one] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (tendsto_atTop_add_const_right _ u ht).eventually (eventually_gt_atTop 0)] with n hn hn'
  simp only [Pi.div_apply]
  rw [← div_self hn.ne' (a:=S n)]
  field_simp

lemma pointwise (ht : Tendsto S l atTop) (hj : Tendsto J l atTop)
    (hr : Tendsto (fun n => (J n:ℝ)/S n) l (𝓝 x)) (hx : x ∈ Ioo (0:ℝ) 1)
    {h₀ : ℝ} (hh : Tendsto H l (𝓝 h₀)) (u : ℝ) :
    Tendsto (fun n => scaledDens (S n) (H n) (J n) u) l (𝓝 (D x * exp ((x-1)*u))) := by
  have htu : Tendsto (fun n => S n+u) l atTop := tendsto_atTop_add_const_right _ u ht
  have hru := shift_ratio ht hr u
  have hdiff : Tendsto (fun n => primeMass (S n+u) - S n) l (𝓝 (-E 1 0+u)) := by
    apply ((primeMass_lim.comp htu).add_const u).congr'
    exact Eventually.of_forall fun n => by simp only [Function.comp_apply]; ring
  have he := ((hh.neg.mul (eps_lim.comp htu)).rexp).const_mul (exp (-u))
  have hp := pow_ratio_lim ht hdiff hr (ratio_mass htu hru)
    (Eventually.of_forall fun _ => mass_pos _)
  have hm := (he.mul (poly_lim htu hj hru hx)).mul hp
  have e : exp (-u)*exp (-h₀*0)*exp (E x 0)*exp (x*(-E 1 0+u)) =
      D x * exp ((x-1)*u) := by
    unfold D
    simp only [← exp_add]
    congr 1
    ring
  rw [e] at hm
  exact hm.congr' (Eventually.of_forall fun _ => (scaledDens_eq ..).symm)

lemma mass_bounds : ∃ C : ℝ, ∀ᶠ T in atTop, -C < primeMass T-T ∧ primeMass T-T ≤ 1 := by
  have he : 0 ≤ E 1 0 :=
    tsum_nonneg (fun i => (loss_bound (by norm_num : (1:ℝ) ∈ Icc 0 1) le_rfl i).1)
  refine ⟨E 1 0 + 1,?_⟩
  have hh : -E 1 0 ∈ Ioo (-(E 1 0 + 1)) 1 := ⟨by linarith,by linarith⟩
  exact (primeMass_lim.eventually (Ioo_mem_nhds hh.1 hh.2)).mono (fun _ h => ⟨h.1,h.2.le⟩)

theorem cost_lim [l.IsCountablyGenerated] (ht : Tendsto S l atTop) (hj : Tendsto J l atTop)
    (hr : Tendsto (fun n => (J n:ℝ)/S n) l (𝓝 x)) (hx : x ∈ Ioo (0:ℝ) 1)
    {h₀ : ℝ} (hh : Tendsto H l (𝓝 h₀)) (hh₀ : ∀ᶠ n in l, 0 ≤ H n) :
    Tendsto (fun n => cost (S n) (H n) (J n)/poisson (S n) (J n)) l
      (𝓝 (D x / (1-x))) := by
  obtain ⟨θ,hxθ,hθ⟩ := exists_between hx.2
  obtain ⟨C,hc⟩ := mass_bounds
  let b := fun u : ℝ => (exp cap * (1-θ)⁻¹ * exp θ) * exp ((θ-1)*u)
  have hb : Integrable b ray :=
    (integrableOn_exp_mul_Ioi (by linarith : θ - 1 < 0) 0).const_mul _
  have hB : ∀ᶠ n in l, ∀ᵐ u ∂ray, ‖scaledDens (S n) (H n) (J n) u‖ ≤ b u := by
    obtain ⟨X,hX⟩ := eventually_atTop.1 hc
    filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop X),
      ht.eventually (eventually_gt_atTop C),hh₀,hr.eventually (gt_mem_nhds hxθ),
      (shift_ratio ht hr (-C)).eventually (gt_mem_nhds hxθ)]
      with n hn htX htC hh' h1 h2
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    obtain ⟨hl,hu'⟩ := hX (S n+u) (by linarith [mem_Ioi.mp hu])
    apply scaledDens_bound hn hh' hu (hx.1.trans hxθ) hθ h1.le _ hu'
    exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
      (by linarith [mem_Ioi.mp hu])) h2.le
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun n => scaledDens (S n) (H n) (J n))
    (f := fun u => D x * exp ((x-1)*u)) b
    (Eventually.of_forall fun _ => (scaledDens_cont ..).aestronglyMeasurable)
    hB hb (Eventually.of_forall fun u => pointwise ht hj hr hx hh u)
  have he : (∫ u, D x * exp ((x-1)*u) ∂ray) = D x/(1-x) := by
    rw [ray,integral_const_mul,integral_exp_mul_Ioi (by linarith [hx.2] : x-1 < 0),
      mul_zero,exp_zero,show x-1 = -(1-x) by ring,neg_div_neg_eq]
    ring
  simp only [scaledDens_integral,he] at h
  exact h

end Whole.Eight
end
end PartEightExposure

/-! ## EightResidual -/
section PartEightResidual
/-! A summable envelope for the interpolated odd-layer error, obtained
entirely from the three fixed shifts 1, 2, 3. -/

noncomputable section
open Real Filter Topology
namespace Whole.Eight

def err (D X : ℝ) (i : ℕ) (v : ℝ) := oddDef i v - D/2 * (v-X)

def envelope (D X : ℝ) (i : ℕ) :=
  |err D X i 1| + 2*|err D X i 2| + |err D X i 3|

def Samples (D X : ℝ) : Prop := Summable (envelope D X)

variable {D X v : ℝ}

theorem samples_of_bound
    (ht : ∀ v : ℝ, 0.73 ≤ v → v ≤ 4.65 → ∀ i : ℕ, 128 ≤ i →
      |U 3 i 1 v - (1/2 + Whole.Small.decay i * D * (X-v))| ≤ Whole.Small.err i) :
    Samples D X := by
  have hs (v : ℝ) (hl : 0.73 ≤ v) (hu : v ≤ 4.65) : Summable (fun i => |err D X i v|) := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/7)
      (by norm_num : (5:ℝ)/7 < 1)).mul_left (10^13)
    apply Summable.of_norm_bounded_eventually hg
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 128] with i hi
    have he := mul_le_mul_of_nonneg_left (ht v hl hu i hi) (by positivity : 0 ≤ (2:ℝ)^i)
    rw [← abs_of_nonneg (show 0 ≤ (2:ℝ)^i by positivity),← abs_mul] at he
    rw [abs_of_pos (show 0 < (2:ℝ)^i by positivity)] at he
    have eq : err D X i v =
        -((2:ℝ)^i * (U 3 i 1 v - (1/2 + Whole.Small.decay i * D * (X-v)))) := by
      unfold err oddDef Whole.Small.decay
      rw [pow_succ]
      have he' : (2:ℝ)^i*(1/2:ℝ)^i = 1 := by rw [← mul_pow]; norm_num
      linear_combination (D/2*(v-X)) * he'
    rw [Real.norm_eq_abs,abs_abs,eq,abs_neg]
    refine he.trans_eq ?_
    unfold Whole.Small.err
    rw [mul_left_comm,← mul_pow]
    norm_num
  exact ((hs 1 (by norm_num) (by norm_num)).add
    ((hs 2 (by norm_num) (by norm_num)).mul_left 2)).add (hs 3 (by norm_num) (by norm_num))

theorem samples_of_tail (h : Whole.Small.TailExpansion) : ∃ D X, 0 < D ∧ Samples D X := by
  obtain ⟨A,D,X,hD,e,_,ht⟩ := h 3 (Or.inl rfl)
  obtain ⟨rfl,_⟩ := e rfl
  exact ⟨D,X,by linarith,samples_of_bound ht⟩

lemma envelope_nn (D X : ℝ) (i : ℕ) : 0 ≤ envelope D X i := by
  unfold envelope
  positivity

lemma err_quad (D X : ℝ) (i : ℕ) (hv : 0.73 ≤ v) :
    |err D X i v| ≤ 5*(1+v)^2 * envelope D X i := by
  let E := err D X i
  let M := envelope D X i
  let r := E v - E 1 - (v-1)*(E 2-E 1)
  have hm : 0 ≤ M := envelope_nn D X i
  have hm' : M = |E 1| + 2*|E 2| + |E 3| := rfl
  have h1 := abs_nonneg (E 1)
  have h2 := abs_nonneg (E 2)
  have h3 := abs_nonneg (E 3)
  have h4 := le_abs_self (E 1)
  have h5 := le_abs_self (E 2)
  have h6 := le_abs_self (E 3)
  have h7 := neg_le_abs (E 1)
  have h8 := neg_le_abs (E 2)
  have h9 := neg_le_abs (E 3)
  have b : -(E 1 - 2*E 2 + E 3) ≤ M := by linarith
  have hr : |r| ≤ 3*(1+v)^2*M := by
    have e : r = -((2:ℝ)^i * (U 3 i 1 v - U 3 i 1 1 - (v-1)*(U 3 i 1 2-U 3 i 1 1))) := by
      unfold r E err oddDef; ring
    rw [e,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
    refine (mul_le_mul_of_nonneg_left (odd_curve i hv) (by positivity : 0 ≤ (2:ℝ)^i)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (le_of_eq ?_) b
    unfold E err oddDef
    ring
  have hl : |E 1 + (v-1)*(E 2-E 1)| ≤ 2*(1+v)^2 * M := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have aux : |v-1| ≤ 1+v := abs_le.mpr (by constructor <;> linarith)
    have aux' : |E 2-E 1| ≤ M := (abs_sub ..).trans (by linarith)
    refine (add_le_add (show |E 1| ≤ M by linarith)
      (mul_le_mul aux aux' (abs_nonneg _) (by linarith))).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hm
  change |E v| ≤ _ * M
  rw [show E v = r + (E 1 + (v-1)*(E 2-E 1)) by unfold r; ring]
  exact (abs_add_le ..).trans ((add_le_add hr hl).trans_eq (by ring))

lemma u_anti (i : ℕ) (hv : 0.73 ≤ v) : 0 ≤ U 3 i 1 v ∧ U 3 i 1 v ≤ U 3 i 1 0.73 := by
  have hh : 0 ≤ v := by linarith
  constructor
  · exact (u_rows 3 i hh).nonneg (fun _ => wt_nonneg _ hh _)
  exact hasSum_le (fun n => Transport.wt_decrease n le_rfl (by norm_num) hv
    (Or.inl (by norm_num))) (u_rows 3 i hh) (u_rows 3 i (by norm_num))

lemma err_linear (D X : ℝ) (i : ℕ) :
    ∃ a b : ℝ, 0 ≤ b ∧ ∀ v, 0.73 ≤ v → |err D X i v| ≤ a + b*v := by
  refine ⟨(2:ℝ)^i*(1/2 + U 3 i 1 0.73) + |D/2| *|X|, |D/2|, abs_nonneg _,fun v hv => ?_⟩
  obtain ⟨h1,h2⟩ := u_anti i hv
  unfold err oddDef
  apply le_trans (abs_sub ..)
  rw [abs_mul, abs_mul (D/2),abs_of_pos (by positivity : 0 < (2:ℝ)^i)]
  have ha : |1/2-U 3 i 1 v| ≤ 1/2 + U 3 i 1 0.73 := abs_le.mpr (by constructor <;> linarith)
  have hb : |v-X| ≤ v+|X| := by simpa only [abs_of_nonneg (show 0 ≤ v by linarith)] using abs_sub v X
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans_eq (by ring)

end Whole.Eight
end
end PartEightResidual

/-! ## EightFinite -/
section PartEightFinite
/-! The cost of stopping at rank j. The three fixed-shift samples determine
the leading term even when the shifts on the odd layers grow with j. -/
noncomputable section
open Real Filter Topology
namespace Whole.Eight

variable {D X h : ℝ} {i j : ℕ}

lemma arg_bounds (hl : 0.73 ≤ h) (hu : h ≤ 4) (hi : i ≤ j) :
    0.73 ≤ arg h j i ∧ arg h j i ≤ 4 + j := by
  have h1 : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hi
  have h2 : 0 ≤ (i:ℝ) := by positivity
  have h3 : 0 < log 2 := log_pos (by norm_num)
  unfold arg
  exact ⟨le_add_of_le_of_nonneg hl (mul_nonneg (by linarith) h3.le),
    add_le_add hu (by nlinarith [Real.log_two_lt_d9])⟩

def row (D X h : ℝ) (j i : ℕ) :=
  if i ≤ j then err D X i (arg h j i) / (j:ℝ)^2 else 0

lemma row_bound (D X : ℝ) (i : ℕ) (hl : 0.73 ≤ h) (hu : h ≤ 4) (hj : 1 ≤ j) :
    ‖row D X h j i‖ ≤ 180 * envelope D X i := by
  have hm := envelope_nn D X i
  rw [row,Real.norm_eq_abs]
  split_ifs with hi
  · obtain ⟨h1,h2⟩ := arg_bounds hl hu hi
    have h3 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have h4 : (1 + arg h j i)^2 ≤ (6*(j:ℝ))^2 := by
      gcongr
      linarith
    rw [abs_div,abs_of_nonneg (sq_nonneg (j:ℝ)),div_le_iff₀ (by positivity)]
    refine (err_quad D X i h1).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4
      (by norm_num : (0:ℝ) ≤ 5)) hm).trans_eq (by ring)
  simp only [abs_zero]
  positivity

lemma finite_value (D X h : ℝ) (j : ℕ) :
    (∑ i ∈ Finset.range (j+1), D/2 * (arg h j i - X)) =
    D/2 * (j+1 : ℝ) * (h-X+log 2*j/2) := by
  induction j generalizing h with
  | zero => simp [arg]
  | succ j ih =>
    rw [Finset.sum_range_succ,show arg h (j+1) (j+1) = h by simp [arg]]
    have he (i : ℕ) : arg h (j+1) i = arg (h+log 2) j i := by unfold arg; push_cast; ring
    simp_rw [he]
    rw [ih]
    push_cast
    ring

lemma finite_error (D X : ℝ) (hh : 0 ≤ h) (hj : 1 ≤ j) :
    (1-U 2 j 1 h)/layerScale j =
      (1/2:ℝ)/(j:ℝ)^2 + (∑' i, row D X h j i) +
      D/2 * (1 + (j:ℝ)⁻¹) * ((h-X)/j + log 2/2) := by
  have ht : (∑' i, row D X h j i) =
      (∑ i ∈ Finset.range (j+1), err D X i (arg h j i)) / (j:ℝ)^2 := by
    rw [tsum_eq_sum (s := Finset.range (j+1)),Finset.sum_div]
    · exact Finset.sum_congr rfl (fun i hi => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    intro i hi
    exact if_neg (by simp at hi; omega)
  have hn : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hr := finite_split j hh
  have he : (1-U 2 j 1 h)/layerScale j =
      ((2:ℝ)^j*(1-U 2 j 1 h))/(j:ℝ)^2 := by
    rw [layerScale,one_div, inv_pow]
    field_simp
  rw [he,hr,ht]
  simp only [err, Finset.sum_sub_distrib,finite_value]
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {J : ι → ℕ} {H : ι → ℝ}

lemma row_lim (D X : ℝ) (i : ℕ) (hj : Tendsto J l atTop)
    (hh : ∀ᶠ n in l, 0.73 ≤ H n ∧ H n ≤ 4) :
    Tendsto (fun n => row D X (H n) (J n) i) l (𝓝 0) := by
  obtain ⟨a,b,hb,h⟩ := err_linear D X i
  have ht : Tendsto (fun n => (J n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hj
  have ht' := ((tendsto_const_nhds (x := a+b*4)).div_atTop ht).div_atTop ht
  have hlim := ht'.add ((tendsto_const_nhds (x := b)).div_atTop ht)
  rw [zero_add] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hh, hj.eventually (eventually_ge_atTop i),ht.eventually (eventually_gt_atTop 0)]
    with n hh' hi hn
  obtain ⟨hl,hu⟩ := arg_bounds hh'.1 hh'.2 hi
  rw [row,if_pos hi, Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (J n:ℝ))]
  refine (div_le_div_of_nonneg_right ((h _ hl).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hu hb) _)) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

lemma rows_lim (hs : Samples D X) (hj : Tendsto J l atTop)
    (hh : ∀ᶠ n in l, 0.73 ≤ H n ∧ H n ≤ 4) :
    Tendsto (fun n => ∑' i, row D X (H n) (J n) i) l (𝓝 0) := by
  have hb : Summable (fun i => 180 * envelope D X i) := Summable.mul_left _ hs
  have hl := tendsto_tsum_of_dominated_convergence
    (f := fun n => row D X (H n) (J n)) (g := fun _ => 0) hb
    (fun i => row_lim D X i hj hh) (by
      filter_upwards [hh,hj.eventually (eventually_ge_atTop 1)] with n hn hj'
      exact fun i => row_bound _ _ i hn.1 hn.2 hj')
  simpa using hl

theorem finite_cost (hs : Samples D X) (hj : Tendsto J l atTop)
    (hh : ∀ᶠ n in l, 0.73 ≤ H n ∧ H n ≤ 4) {h₀ : ℝ} (hh₀ : Tendsto H l (𝓝 h₀)) :
    Tendsto (fun n => (1 - U 2 (J n) 1 (H n)) / layerScale (J n)) l (𝓝 (log 2*D/4)) := by
  have ht : Tendsto (fun n => (J n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hj
  have hr := (rows_lim hs hj hh)
  have h1 := ((tendsto_const_nhds (x := (1/2:ℝ))).div_atTop ht).div_atTop ht
  have h2 := ((tendsto_inv_atTop_zero.comp ht).const_add 1).const_mul (D/2)
  have h3 := (((hh₀.sub_const X).div_atTop ht).add_const (log 2/2))
  have h := (h1.add hr).add (h2.mul h3)
  rw [show 0+0+D/2*(1+0)*(0+log 2/2) = log 2*D/4 by ring] at h
  apply h.congr'
  filter_upwards [hh,hj.eventually (eventually_ge_atTop 1)] with n hn hj'
  rw [finite_error D X (by linarith [hn.1]) hj']
  simp only [Function.comp_apply,pow_two,div_eq_mul_inv,mul_inv_rev]
  ring

end Whole.Eight
end
end PartEightFinite

/-! ## EightLocal -/
section PartEightLocal
/-! At bounded displacements the two parts of the normalized deficit converge
to the two exponentials in the lattice profile. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace Whole.Eight

def A (Po y : ℝ) := log 2 * Po / 4 * (z y)^2
def C (y : ℝ) := (D (z y) / (1-z y)) / √(2 * π * z y)
def adj (y T h : ℝ) (j : ℕ) := (1 - exp (-h*eps T)*W T h j) / B y T
def finiteLoss (y T h : ℝ) (j : ℕ) := (1 - U 2 j 1 h) / B y T

variable {Po X y v h h₀ t : ℝ} {k i : ℕ}

lemma A_pos (hp : 0 < Po) (hy : Root y) : 0 < A Po y := by
  have := hy.zpos
  unfold A
  positivity

lemma C_pos (hy : Root y) : 0 < C y := by
  have := hy.zpos
  have := sub_pos.mpr hy.zlt
  have := D_pos (z y)
  unfold C
  positivity

lemma layerScale_pos (hk : 0 < k) : 0 < layerScale k := by unfold layerScale; positivity

lemma cost_nonneg (t h : ℝ) (k : ℕ) : 0 ≤ cost t h k := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_nonneg (exp_pos _).le (P_pos (m:=2) (show 1 < 1+u by linarith [hu.1]) k).le

lemma adj_split (hh : 0 < h) (y T : ℝ) (k : ℕ) :
    adj y T h k = finiteLoss y T h k + cost T h k / B y T := by
  rw [adj,finiteLoss,← add_div,← cost_plus T hh k]
  ring

lemma adj_le (y : ℝ) (hle : W t h k ≤ W t h i) : adj y t h i ≤ adj y t h k := by
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hle (exp_pos _).le) _) (B_pos ..).le

variable {ι : Type*} {l : Filter ι} {T H : ι → ℝ} {J : ι → ℕ}

theorem Near.finite_lim (n : Near y l T J v) (hy : Root y) (hs : Samples Po X)
    (hh : Tendsto H l (𝓝 h₀)) (hr : ∀ᶠ i in l, 0.73 ≤ H i ∧ H i ≤ 4) :
    Tendsto (fun i => finiteLoss y (T i) (H i) (J i)) l (𝓝 (A Po y * exp (-log 2*v))) := by
  have e := (finite_cost hs (n.rank_top hy) hr hh).mul n.layer_lim
  rw [← mul_assoc,← A] at e
  apply e.congr'
  filter_upwards [(n.rank_top hy).eventually (eventually_gt_atTop 0)] with i hi
  dsimp only [finiteLoss]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (layerScale_pos hi).ne']

variable [l.IsCountablyGenerated]

theorem Near.initial_lim (n : Near y l T J v) (hy : Root y)
    (hh : Tendsto H l (𝓝 h₀)) (hr : ∀ᶠ i in l, 0 ≤ H i) :
    Tendsto (fun i => cost (T i) (H i) (J i) / B y (T i)) l (𝓝 (C y * exp (log y*v))) := by
  have e := (cost_lim n.top (n.rank_top hy) n.ratio ⟨hy.zpos,hy.zlt⟩ hh hr).mul (n.poisson_lim hy)
  rw [show D (z y)/(1-z y) * (exp (log y*v) / √(2*π*z y)) = C y * exp (log y*v)
    by unfold C; ring] at e
  apply e.congr'
  filter_upwards [n.top.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < poisson (T i) (J i) := by
    have := eps_pos (T i)
    have := Nat.factorial_pos (J i)
    unfold poisson
    positivity
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

theorem Near.adj_lim (n : Near y l T J v) (hy : Root y) (hs : Samples Po X)
    (hh : Tendsto H l (𝓝 h₀)) (hr : ∀ᶠ i in l, 0.73 ≤ H i ∧ H i ≤ 4) :
    Tendsto (fun i => adj y (T i) (H i) (J i)) l (𝓝 (profile (A Po y) (C y) y v)) := by
  apply ((n.finite_lim hy hs hh hr).add
    (n.initial_lim hy hh (hr.mono (fun _ h => by linarith [h.1])))).congr'
  filter_upwards [hr] with i hi
  exact (adj_split (by linarith [hi.1] : 0 < H i) ..).symm

end Whole.Eight
end
end PartEightLocal

/-! ## EightBounds -/
section PartEightBounds
/-! The normalized deficit excludes all sufficiently distant ranks. On the
upper side, order of the initial integrals replaces a separate estimate of
the coefficients outside the central window. -/
noncomputable section
open Real Filter Set Topology
namespace Whole.Eight

variable {a y v w Po X : ℝ} {ι : Type*} {l : Filter ι} {T H : ι → ℝ} {J K : ι → ℕ}

lemma scale_anti {i k : ℕ} (hi : 3 ≤ i) (hik : i ≤ k) : layerScale k ≤ layerScale i := by
  induction k,hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    unfold layerScale
    rw [pow_succ ((1/2:ℝ)) k,Nat.cast_add,Nat.cast_one,mul_comm ((1/2:ℝ)^k),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : (3:ℝ) ≤ k := by exact_mod_cast hi.trans hk
    nlinarith

lemma Near.offset_add (n : Near y l T K v) (L : ℕ) :
    Near y l T (fun i => K i + L) (v+L) := by
  refine ⟨n.top,(n.shift.add_const (L:ℝ)).congr' ?_⟩
  exact Eventually.of_forall fun i => by simp only [off,Nat.cast_add]; ring

lemma Near.offset_sub (n : Near y l T K v) (hy : Root y) (L : ℕ) :
    Near y l T (fun i => K i - L) (v-L) := by
  refine ⟨n.top,(n.shift.sub_const (L:ℝ)).congr' ?_⟩
  filter_upwards [(n.rank_top hy).eventually (eventually_ge_atTop L)] with i hi
  simp only [off,Nat.cast_sub hi]
  ring

lemma large_L (hp : 0 < Po) (hy : Root y) (v w : ℝ) :
    ∃ L : ℕ, w < A Po y/2 * exp (-log 2 * (v-L)) ∧ w < C y * exp (log y * (v+L)) := by
  have ht : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun L : ℕ => -log 2*(v-L)) atTop atTop := by
    apply ((tendsto_atTop_add_const_right _ (-v) ht).const_mul_atTop
      (log_pos (show (1:ℝ) < 2 by norm_num))).congr'
    exact Eventually.of_forall fun _ => by ring
  have hr := (tendsto_atTop_add_const_left _ v ht).const_mul_atTop (log_pos hy.1)
  have h₁ := (tendsto_exp_atTop.comp hl).const_mul_atTop (half_pos (A_pos hp hy))
  have h₂ := (tendsto_exp_atTop.comp hr).const_mul_atTop (C_pos hy)
  exact ((h₁.eventually (eventually_gt_atTop w)).and (h₂.eventually (eventually_gt_atTop w))).exists

lemma Tie.adj_bounds {t h : ℝ} {j k : ℕ} (he : Tie t h j) (ha : Anchor a) (y : ℝ)
    (hk : 2 ≤ k) :
    finiteLoss y t h j ≤ adj y t h k ∧ cost t h j / B y t ≤ adj y t h k := by
  have hu := adj_le y (he.best k hk)
  rw [adj_split he.pos] at hu
  have h1 := div_nonneg (cost_nonneg t h j) (B_pos y t).le
  have h2 : 0 ≤ finiteLoss y t h j :=
    div_nonneg (sub_nonneg.mpr (ha.below (he.above ha).le he.rank).le) (B_pos ..).le
  exact ⟨(le_add_of_nonneg_right h1).trans hu,(le_add_of_nonneg_left h2).trans hu⟩

lemma below_bound {j i : ℕ} {t h : ℝ} (hj : 3 ≤ j) (hji : j ≤ i) (hp : 0 < Po)
    (hle : log 2*Po/4/2 ≤ (1-U 2 j 1 h)/layerScale j) :
    log 2*Po/4/2 * (layerScale i / B y t) ≤ finiteLoss y t h j := by
  rw [finiteLoss,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (scale_anti hj hji)
    (by positivity)).trans ((le_div_iff₀ (layerScale_pos (by omega))).mp hle)) (B_pos ..).le

theorem eventual_window [l.IsCountablyGenerated]
    (ha : Anchor a) (hy : Root y) (hp : 0 < Po) (hs : Samples Po X)
    (n : Near y l T K v) (he : ∀ᶠ i in l, Tie (T i) (H i) (J i)) :
    ∃ M : ℝ, ∀ᶠ i in l, |off y (T i) (J i)| ≤ M := by
  have hh := limit_shift ha n.top he
  have hr := limit_window ha n.top he
  have hj := limit_rank ha n.top he
  have hk := n.rank_top hy
  have hbase := n.adj_lim hy hs hh hr
  obtain ⟨L,hlo,hhi⟩ := large_L hp hy v (profile (A Po y) (C y) y v)
  have hl := (n.offset_sub hy L).layer_lim.const_mul (log 2*Po/4/2)
  rw [show log 2*Po/4/2 * (z y^2 * exp (-log 2*(v-L))) =
    A Po y/2 * exp (-log 2*(v-L)) by unfold A; ring] at hl
  have hu := (n.offset_add L).initial_lim hy hh (he.mono (fun _ hi => hi.pos.le))
  have hfinite := finite_cost hs hj hr hh
  have hpos : 0 < log 2 * Po / 4 := by positivity
  refine ⟨|v| + 1 + L,?_⟩
  filter_upwards [he,hbase.eventually_lt hl hlo,hbase.eventually_lt hu hhi,
    hk.eventually (eventually_ge_atTop 2),hj.eventually (eventually_ge_atTop 3),
    hfinite.eventually (lt_mem_nhds (half_lt_self hpos)),
    n.shift.abs.eventually (gt_mem_nhds (lt_add_one |v|))] with i hi h₁ h₂ hki hji hf hv
  obtain ⟨h₃,h₄⟩ := hi.adj_bounds ha y hki
  have hmin : K i-L < J i := by
    by_contra! h
    exact h₁.not_ge ((below_bound hji h hp hf.le).trans h₃)
  have hmax : J i ≤ K i+L := by
    by_contra! h
    exact h₂.not_ge ((div_le_div_of_nonneg_right
      (cost_order hi.pos h (hi.best _ (by omega))) (B_pos ..).le).trans h₄)
  have hmin' : (K i:ℝ) ≤ J i + (L:ℝ) := by exact_mod_cast (show K i ≤ J i + L by omega)
  have hmax' : (J i:ℝ) ≤ K i + (L:ℝ) := by exact_mod_cast hmax
  obtain ⟨hl',hu'⟩ := abs_lt.mp hv
  unfold off at hl' hu' ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Whole.Eight
end
end PartEightBounds

/-! ## EightPrime -/
section PartEightPrime
/-! The prime secant tends to the strictly positive logarithmic moment.
The short prime integral is negligible compared with the endpoint scale. -/
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace Whole.Eight
open Transport

def dStar (a : ℝ) := moment 2 1 1 a
def secTerm (a h : ℝ) (n : rough 2 1) :=
  wt 1 a n.val / (h + log n.val)
def sec (a h : ℝ) := ∑' n, secTerm a h n

variable {j : ℕ} {a h t y : ℝ} {ι : Type*} {l : Filter ι} {T H : ι → ℝ} {J : ι → ℕ}

lemma dStar_pos (ha : 0 < a) : 0 < dStar a := by
  have hp (n : rough 2 1) : 0 < squaredWeight 1 a n.val := by
    have hd := rough_denom n ha.le (Or.inl ha)
    exact div_pos (div_pos (Real.rpow_pos_of_pos
      (by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1) _) hd) hd
  exact (squared_summable ha ((baseSum 2).converges 1 le_rfl ha.le)).tsum_pos
    (fun n => (hp n).le) ⟨_,Last.rough_pow Nat.prime_two 1⟩ (hp _)

lemma sec_dom (ha : 0 < a) (hh : a ≤ h) (n : rough 2 1) :
    ‖secTerm a h n‖ ≤ squaredWeight 1 a n.val := by
  have hd := rough_denom n ha.le (Or.inl ha)
  have hp := wt_nonneg 1 ha.le n.val
  rw [secTerm,Real.norm_of_nonneg (div_nonneg hp (by linarith))]
  exact div_le_div_of_nonneg_left hp hd (by linarith)

lemma sec_lim (ha : 0 < a) (hh : Tendsto H l (𝓝 a)) (hle : ∀ᶠ i in l, a ≤ H i) :
    Tendsto (fun i => sec a (H i)) l (𝓝 (dStar a)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f:=fun i => secTerm a (H i)) (g:=fun n : rough 2 1 => squaredWeight 1 a n.val)
    (squared_summable ha ((baseSum 2).converges 1 le_rfl ha.le)) ?_
    (hle.mono fun _ hi => sec_dom ha hi)
  intro n
  exact tendsto_const_nhds.div (hh.add_const _) (rough_denom n ha.le (Or.inl ha)).ne'

lemma prime_diff (ha : Anchor a) (hh : a ≤ h) :
    1 - U 2 1 1 h = (h-a)*sec a h := by
  have hc : Summable (secTerm a h) :=
    Summable.of_norm_bounded (squared_summable ha.pos ((baseSum 2).converges 1 le_rfl ha.pos.le))
      (sec_dom ha.pos hh)
  nth_rw 1 [← ha.eq]
  refine ((u_rows 2 1 ha.pos.le).sub (u_rows 2 1 (ha.pos.le.trans hh))).unique ?_
  refine (hc.hasSum.mul_left (h-a)).congr_fun (fun n => ?_)
  have hd := rough_denom n ha.pos.le (Or.inl ha.pos)
  have he : 0 < h + log n.val := by linarith
  simp only [secTerm,wt]
  field_simp
  ring

lemma poisson_one (hy : Root y) :
    Tendsto (fun t => poisson t 1/B y t) atTop (𝓝 0) := by
  apply (exp_linear_log (log 2/y - 1) (log 2*c y - 1) (by linarith [hy.small])).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [poisson,eps,pow_one,Nat.factorial_one,Nat.cast_one,div_one,B,logB]
  rw [show exp (-t)*t = exp (-t + log t) by rw [exp_add, exp_log ht], ← exp_sub]
  congr 1
  ring

lemma cost_one_bound :
    ∃ M : ℝ, ∀ᶠ t in atTop, ∀ h, 0 ≤ h → cost t h 1/poisson t 1 ≤ M := by
  let θ : ℝ := 1/2
  have hp : 0 < θ := by unfold θ; norm_num
  have hl : θ < 1 := by unfold θ; norm_num
  let b := fun u : ℝ => (exp cap * (1-θ)⁻¹ * exp θ) * exp ((θ-1)*u)
  have hb : Integrable b ray :=
    (integrableOn_exp_mul_Ioi (by linarith : θ-1 < 0) 0).const_mul _
  obtain ⟨_,hC⟩ := mass_bounds
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (hC.and (primeMass_top.eventually (eventually_ge_atTop 2)))
  refine ⟨∫ u, b u ∂ray,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop 2] with t ht ht2 h hh
  rw [← scaledDens_integral]
  have hdom : ∀ᵐ u ∂ray, ‖scaledDens t h 1 u‖ ≤ b u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    obtain ⟨h₁,h₂⟩ := hX (t+u) (by linarith [mem_Ioi.mp hu])
    apply scaledDens_bound (by linarith) hh hu hp hl _ _ h₁.2
    · rw [div_le_iff₀ (by linarith : 0 < t)]
      unfold θ
      push_cast
      linarith
    rw [div_le_iff₀ (by linarith : 0 < primeMass (t+u))]
    unfold θ
    push_cast
    linarith
  exact integral_mono_ae (hb.mono' (scaledDens_cont ..).aestronglyMeasurable hdom) hb
    (hdom.mono (fun _ hu => (le_abs_self _).trans hu))

lemma cost_one_lim (hy : Root y) (ht : Tendsto T l atTop)
    (hh : ∀ᶠ i in l, 0 ≤ H i) :
    Tendsto (fun i => cost (T i) (H i) 1 / B y (T i)) l (𝓝 0) := by
  obtain ⟨M,hM⟩ := cost_one_bound
  have hm := ((poisson_one hy).comp ht).const_mul M
  rw [mul_zero] at hm
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (cost_nonneg ..)
    (B_pos ..).le) ?_ hm
  filter_upwards [ht.eventually hM,hh,ht.eventually (eventually_gt_atTop 0)] with i hi hh' hp
  have he : 0 < poisson (T i) 1 := by
    unfold poisson
    have := eps_pos (T i)
    positivity
  simp only [Function.comp_apply,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ he).mp (hi _ hh')) (B_pos ..).le

lemma Tie.adj_prime (he : Tie t h j) (ha : Anchor a) (y : ℝ) :
    adj y t h j = (h-a)/B y t * sec a h + cost t h 1 / B y t := by
  have : adj y t h j = adj y t h 1 := by rw [adj,adj,he.eq]
  rw [this,adj_split he.pos,finiteLoss,prime_diff ha (he.above ha).le,div_mul_eq_mul_div]

theorem transfer (ha : Anchor a) (hy : Root y) (ht : Tendsto T l atTop)
    (he : ∀ᶠ i in l, Tie (T i) (H i) (J i))
    {w : ℝ} (hw : Tendsto (fun i => adj y (T i) (H i) (J i)) l (𝓝 w)) :
    Tendsto (fun i => (H i-a)/B y (T i)) l (𝓝 (w / dStar a)) := by
  have hc := cost_one_lim hy ht (he.mono (fun _ hi => hi.pos.le))
  have hs := sec_lim ha.pos (limit_shift ha ht he) (he.mono (fun _ hi => (hi.above ha).le))
  have hm := (hw.sub hc).div hs (dStar_pos ha.pos).ne'
  rw [sub_zero] at hm
  apply hm.congr'
  filter_upwards [he,hs.eventually (lt_mem_nhds (dStar_pos ha.pos))] with i hi hp
  rw [Pi.div_apply,hi.adj_prime ha, add_sub_cancel_right, mul_div_cancel_right₀ _ hp.ne']

end Whole.Eight
end
end PartEightPrime

/-! ## EightMinimum -/
section PartEightMinimum
/-! Compactness of the fractional part identifies the leading term,
including near ties of adjacent translates. All estimates are uniform in
the choice of a tying rank. -/
noncomputable section
open Real Filter Set Topology
namespace Whole.Eight

def phase (Po y t : ℝ) := Phi (A Po y) (C y) y (R y t)
def approxRank (Po y t : ℝ) := (pick (A Po y) (C y) y (R y t)).toNat

variable {a y v w Po X : ℝ} {T H : ℕ → ℝ} {J K : ℕ → ℕ}

lemma approx_eq (Po : ℝ) (hy : Root y) :
    ∀ᶠ t in atTop, let o := off y t (approxRank Po y t)
                   o ∈ Icc (pivot (A Po y) (C y) y) (pivot (A Po y) (C y) y+1) ∧
                   phase Po y t = profile (A Po y) (C y) y o := by
  filter_upwards [(R_lim hy).eventually (eventually_ge_atTop (-(pivot (A Po y) (C y) y)))]
    with t ht
  obtain ⟨hl,hu⟩ := pick_bounds (A Po y) (C y) y (R y t)
  have hn : (0:ℤ) ≤ pick (A Po y) (C y) y (R y t) := by
    have hn' : (0:ℝ) ≤ pick (A Po y) (C y) y (R y t) := by linarith
    exact_mod_cast hn'
  have e : (approxRank Po y t:ℝ) = pick (A Po y) (C y) y (R y t) := by
    rw [← Int.cast_natCast,approxRank,Int.toNat_of_nonneg hn]
  simp only [off,e,phase]
  exact ⟨⟨hl.le,hu⟩,Phi_eq ..⟩

lemma approx_subseq (Po : ℝ) (hy : Root y) (ht : Tendsto T atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, Near y atTop (T ∘ φ) (approxRank Po y ∘ T ∘ φ) v := by
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq'
    (x:=fun i => off y (T i) (approxRank Po y (T i)))
    ((ht.eventually (approx_eq Po hy)).mono (fun _ hi => hi.1)).frequently
  exact ⟨φ,hφ,v,ht.comp hφ.tendsto_atTop,hv⟩

lemma Near.phase_lim (n : Near y atTop T (approxRank Po y ∘ T) v) (hy : Root y) :
    Tendsto (fun i => phase Po y (T i)) atTop (𝓝 (profile (A Po y) (C y) y v)) := by
  apply ((profile_cont ..).continuousAt.tendsto.comp n.shift).congr'
  exact (n.top.eventually (approx_eq Po hy)).mono fun _ hi => hi.2.symm

lemma Near.comp {φ : ℕ → ℕ} (n : Near y atTop T K v) (hφ : StrictMono φ) :
    Near y atTop (T ∘ φ) (K ∘ φ) v :=
  ⟨n.top.comp hφ.tendsto_atTop,n.shift.comp hφ.tendsto_atTop⟩

theorem rank_bound (ha : Anchor a) (hy : Root y) (hp : 0 < Po) (hs : Samples Po X) :
    ∃ M : ℝ, ∀ᶠ t in atTop, ∀ h j, Tie t h j → |off y t j| ≤ M := by
  by_contra hn
  have hbad (i : ℕ) : ∃ t h j, (i:ℝ) ≤ t ∧ Tie t h j ∧ (i:ℝ) < |off y t j| := by
    by_contra! h
    refine hn ⟨i,?_⟩
    filter_upwards [eventually_ge_atTop (i:ℝ)] with t ht x j he
    exact h t x j ht he
  choose T H J hb using hbad
  have ht := tendsto_atTop_mono (fun i => (hb i).1) tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ,v,n⟩ := approx_subseq Po hy ht
  have he : ∀ᶠ i in atTop, Tie ((T ∘ φ) i) ((H ∘ φ) i) ((J ∘ φ) i) :=
    Eventually.of_forall fun i => (hb (φ i)).2.1
  obtain ⟨M,hM⟩ := eventual_window ha hy hp hs n he
  have hm : Tendsto (fun i => (φ i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨i,hi,hm'⟩ := (hM.and (hm.eventually (eventually_ge_atTop M))).exists
  exact (hb (φ i)).2.2.not_ge (hi.trans hm')

lemma minimum_limit (ha : Anchor a) (hy : Root y) (hp : 0 < Po) (hs : Samples Po X)
    (he : ∀ᶠ i in atTop, Tie (T i) (H i) (J i))
    (n : Near y atTop T (approxRank Po y ∘ T) v) (m : Near y atTop T J w) :
    Tendsto (fun i => adj y (T i) (H i) (J i)) atTop (𝓝 (profile (A Po y) (C y) y v)) := by
  have hh := limit_shift ha n.top he
  have hr := limit_window ha n.top he
  have hj := m.adj_lim hy hs hh hr
  have hle : profile (A Po y) (C y) y w ≤ profile (A Po y) (C y) y v := by
    refine le_of_tendsto_of_tendsto hj (n.adj_lim hy hs hh hr) ?_
    filter_upwards [he,(n.rank_top hy).eventually (eventually_ge_atTop 2)] with i hi hk
    exact adj_le _ (hi.best _ hk)
  have hge : profile (A Po y) (C y) y v ≤ profile (A Po y) (C y) y w := by
    refine le_of_tendsto_of_tendsto (n.phase_lim hy)
      ((profile_cont ..).continuousAt.tendsto.comp m.shift) ?_
    apply Eventually.of_forall
    intro i
    simpa only [off,phase,Int.cast_natCast,Function.comp_apply] using
      Phi_min (A_pos hp hy) (C_pos hy) hy.1 (R y (T i)) (J i)
  rwa [← le_antisymm hle hge]

def remainder (Po y a t h : ℝ) := (h-a)/B y t * dStar a - phase Po y t

lemma remainder_subseq (ha : Anchor a) (hy : Root y) (hp : 0 < Po) (hs : Samples Po X)
    (he : ∀ᶠ i in atTop, Tie (T i) (H i) (J i))
    (n : Near y atTop T (approxRank Po y ∘ T) v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => remainder Po y a (T (φ i)) (H (φ i))) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := eventual_window ha hy hp hs n he
  obtain ⟨w,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq'
    (x:=fun i => off y (T i) (J i))
    (hM.mono (fun _ hi => show _ ∈ Icc (-M) M from abs_le.mp hi)).frequently
  have m : Near y atTop (T ∘ φ) (J ∘ φ) w := ⟨n.top.comp hφ.tendsto_atTop,hv⟩
  have he' : ∀ᶠ i in atTop, Tie ((T ∘ φ) i) ((H ∘ φ) i) ((J ∘ φ) i) :=
    hφ.tendsto_atTop.eventually he
  have hu := minimum_limit ha hy hp hs he' (n.comp hφ) m
  have hl := ((transfer ha hy m.top he' hu).mul_const (dStar a)).sub ((n.comp hφ).phase_lim hy)
  rw [div_mul_cancel₀ _ (dStar_pos ha.pos).ne',sub_self] at hl
  exact ⟨φ,hφ,hl⟩

theorem asymptotic (ha : Anchor a) (hy : Root y) (hp : 0 < Po) (hs : Samples Po X)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ t in atTop, ∀ h j, Tie t h j → |remainder Po y a t h| < δ := by
  by_contra hn
  have hbad (i : ℕ) : ∃ t h j, (i:ℝ) ≤ t ∧ Tie t h j ∧ δ ≤ |remainder Po y a t h| := by
    by_contra! h
    apply hn
    filter_upwards [eventually_ge_atTop (i:ℝ)] with t ht x j he
    exact h t x j ht he
  choose T H J hb using hbad
  have ht := tendsto_atTop_mono (fun i => (hb i).1) tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ,v,n⟩ := approx_subseq Po hy ht
  have he : ∀ᶠ i in atTop, Tie ((T ∘ φ) i) ((H ∘ φ) i) ((J ∘ φ) i) :=
    Eventually.of_forall fun i => (hb (φ i)).2.1
  obtain ⟨ψ,_,hl⟩ := remainder_subseq ha hy hp hs he n
  obtain ⟨i,hi⟩ := (hl.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa using hd))).exists
  exact (hb (φ (ψ i))).2.2.not_gt hi

end Whole.Eight
end
end PartEightMinimum

/-! ## EightFarhi -/
section PartEightFarhi
/-! Translation of the endpoint data from the formal Farhi theorem. -/
noncomputable section
namespace Whole.Eight

lemma rough_eq_farhi {j : ℕ} (hj : 0 < j) : rough 2 j = Farhi.layer j := by
  rw [all_rough]
  ext n
  refine ⟨fun hn => hn.2, fun hn => ⟨?_,hn⟩⟩
  rintro rfl
  have : rank 0 = j := hn
  simp [rank] at this
  omega

lemma wt_eq_farhi (h : ℝ) (n : ℕ) : wt 1 h n = Farhi.w h n := by
  simp [wt,Farhi.w,Real.rpow_neg_one,div_eq_mul_inv,mul_comm,add_comm]

lemma U_eq_farhi (h : ℝ) {j : ℕ} (hj : 0 < j) :
    U 2 j 1 h = Farhi.F h (Farhi.layer j) := by
  rw [U,mass,rough_eq_farhi hj,← tsum_subtype,Farhi.F]
  exact tsum_congr fun _ => wt_eq_farhi _ _

lemma prime_eq_farhi (h : ℝ) : U 2 1 1 h = Farhi.piSum h := by
  have he : Farhi.layer 1 = Farhi.primes :=
    Set.ext fun _ => ArithmeticFunction.cardFactors_eq_one_iff_prime
  rw [U_eq_farhi _ (by decide), he, Farhi.piSum]

theorem farhi_anchor : Anchor Farhi.threshold where
  low := lt_trans (by norm_num) Farhi.threshold_spec.low
  high := lt_trans Farhi.threshold_spec.high (by norm_num)
  eq := (prime_eq_farhi _).trans Farhi.threshold_spec.eq
  strict j hj := by
    rw [U_eq_farhi _ (by omega)]
    exact Farhi.composite_bound Farhi.threshold_spec.low.le (Farhi.layer_primitive (by omega))
      (fun n hn hp => (Set.disjoint_left.mp (Farhi.layer_disjoint hj)) hp hn)
  challenger v hv := by
    obtain ⟨k,hk,he⟩ := Farhi.layers_beat_primes hv 1
    exact ⟨k,hk,by rw [prime_eq_farhi,U_eq_farhi _ (by omega)]; exact he⟩

end Whole.Eight
end
end PartEightFarhi

/-! ## Eight -/
section PartEight
/-! Theorem 8, near exponent one. The crossing is the actual minimum over
the admissible layers. All constants are specified by their defining sums
or products. The only parameter of the final theorem is the unique real
root above one. -/
noncomputable section
open Real Filter Set Topology
namespace Whole.Eight

def Po := Small.Six.B 3
def hStar := Farhi.threshold
def time (u : ℝ) := log (1/u)
def oscillation (y : ℝ) := Phi (A Po y) (C y) y

theorem Po_eq (h : ℝ) : Small.Six.G 3 h 2 0 = (Po:ℂ) := by
  open Small.Six in
    rw [G,L_zero,corSum,Po,Small.Six.B,Complex.ofReal_exp,Complex.ofReal_tsum]
  simp only [Small.Six.corr_two_value (show Small.Cutoff 3 from Or.inl rfl)]

theorem Po_pos : 0 < Po := exp_pos _

theorem samples : Samples Po (Small.Six.X 3) := by
  apply samples_of_bound
  intro v hl hu i _
  simpa only [Small.Six.A_three,Po] using
    Small.Six.coefficient (show Small.Cutoff 3 from Or.inl rfl) hl hu i

theorem dStar_sum :
    HasSum (fun p : {n : ℕ | n.Prime} =>
      1/((p.val:ℝ) * (log p.val + hStar)^2)) (dStar hStar) := by
  have he : {n : ℕ | n.Prime} = rough 2 1 := Set.ext (fun _ => (rough_prime_iff _).symm)
  rw [he]
  refine (Transport.squared_summable farhi_anchor.pos
    ((baseSum 2).converges 1 le_rfl farhi_anchor.pos.le)).hasSum.congr_fun (fun n => ?_)
  rw [Transport.squaredWeight,wt,Real.rpow_neg_one,hStar,add_comm Farhi.threshold]
  simp only [mul_inv,sq,div_eq_mul_inv]
  ring

theorem hStar_spec : U 2 1 1 hStar = 1 := farhi_anchor.eq

theorem hStar_unique {h : ℝ} (hh : 0 ≤ h) : U 2 1 1 h = 1 ↔ h = hStar := by
  rw [prime_eq_farhi,Farhi.threshold_unique hh,hStar]

lemma Root.le {x y : ℝ} (hx : Root x) (hy : Root y) : x ≤ y := by
  by_contra! h
  have hl := log_le_sub_one_of_pos (div_pos hx.pos hy.pos)
  rw [log_div hx.pos.ne' hy.pos.ne'] at hl
  have hu : x/y-1 < x-y := by
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hy.pos]
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hy.1)]
  linarith [hx.balance,hy.balance]

theorem unique_root : ∃! y, Root y := by
  obtain ⟨y,hy⟩ := root_exists
  exact ⟨y,hy,fun _ hx => le_antisymm (hx.le hy) (hy.le hx)⟩

lemma time_lim : Tendsto time (𝓝[>] 0) atTop := by
  unfold time
  simpa only [one_div,Function.comp_def] using
    (tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)))

lemma eps_time {u : ℝ} (hu : 0 < u) : eps (time u) = u := by
  rw [time,eps,one_div,log_inv,neg_neg,exp_log hu]

variable {y : ℝ}

theorem oscillation_min (hy : Root y) (v : ℝ) :
    IsLeast (Set.range (fun k : ℤ => A Po y * (2:ℝ)^(v-k) + C y * y^((k:ℝ)-v)))
      (oscillation y v) := by
  have he (k : ℤ) : A Po y * (2:ℝ)^(v-k) + C y * y^((k:ℝ)-v) =
      profile (A Po y) (C y) y (k-v) := by rw [profile_eq hy.1, neg_sub]
  refine ⟨⟨pick (A Po y) (C y) y v,(he _).trans (Phi_eq ..).symm⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  simp only [he]
  exact Phi_min (A_pos Po_pos hy) (C_pos hy) hy.1 v k

theorem oscillation_spec (hy : Root y) :
    (∀ v, 0 < oscillation y v) ∧ Continuous (oscillation y) ∧
    Function.Periodic (oscillation y) 1 ∧ (∃ v w, oscillation y v < oscillation y w) :=
  ⟨Phi_pos (A_pos Po_pos hy) (C_pos hy) y,
    Phi_continuous (A_pos Po_pos hy) (C_pos hy) hy.1,Phi_periodic _ _ _,
    Phi_nonconstant (A_pos Po_pos hy) (C_pos hy) hy.1⟩

theorem crossing_min :
    ∀ᶠ u in 𝓝[>] (0:ℝ), IsLeast (crossings (1+u)) (threshold (1+u)) := by
  filter_upwards [time_lim.eventually (tie_exists farhi_anchor),self_mem_nhdsWithin]
    with u hu hp
  obtain ⟨_,he⟩ := hu
  have h := he.isLeast
  rwa [eps_time hp] at h

theorem all_tied_ranks (hy : Root y) :
    ∃ M : ℝ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j : ℕ, 2 ≤ j →
      U 2 j (1+u) (threshold (1+u)) = U 2 1 (1+u) (threshold (1+u)) →
      |(j:ℝ) - R y (time u)| ≤ M := by
  obtain ⟨M,hM⟩ := rank_bound farhi_anchor hy Po_pos samples
  refine ⟨M,?_⟩
  filter_upwards [time_lim.eventually (tie_exists farhi_anchor),time_lim.eventually hM,
    self_mem_nhdsWithin] with u hu hm hp j hj he
  obtain ⟨i,hi⟩ := hu
  apply hm _ _ ((hi.eq_iff hj).mp ?_)
  rwa [W,W,eps_time hp]

theorem periodic_limit (hy : Root y) :
    Tendsto (fun u => (threshold (1+u) - hStar) / B y (time u) * dStar hStar -
      oscillation y (R y (time u))) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have hl := asymptotic farhi_anchor hy Po_pos samples δ hd
  filter_upwards [time_lim.eventually (tie_exists farhi_anchor),time_lim.eventually hl,
    self_mem_nhdsWithin] with u hu hm hp
  obtain ⟨i,hi⟩ := hu
  have e := hm _ i hi
  rw [eps_time hp] at e
  rw [Real.dist_eq,sub_zero]
  exact e

/-- Theorem 8. The error is additive inside the periodic factor. -/
theorem theorem_eight (hy : Root y) :
    (∀ᶠ u in 𝓝[>] (0:ℝ), IsLeast (crossings (1+u)) (threshold (1+u))) ∧
    (∃ M : ℝ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j : ℕ, 2 ≤ j →
      U 2 j (1+u) (threshold (1+u)) = U 2 1 (1+u) (threshold (1+u)) →
      |(j:ℝ) - R y (time u)| ≤ M) ∧
    (∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 0) ∧ ∀ u : ℝ,
      threshold (1+u) - hStar = B y (time u) / dStar hStar *
        (oscillation y (R y (time u)) + r u)) ∧
    (∀ v, 0 < oscillation y v) ∧ Continuous (oscillation y) ∧
    Function.Periodic (oscillation y) 1 ∧ (∃ v w, oscillation y v < oscillation y w) := by
  refine ⟨crossing_min,all_tied_ranks hy,⟨_,periodic_limit hy,?_⟩,oscillation_spec hy⟩
  intro u
  have hp : 0 < dStar hStar := dStar_pos farhi_anchor.pos
  have hb := B_pos y (time u)
  rw [add_sub_cancel]
  field_simp

end Whole.Eight
end
end PartEight
