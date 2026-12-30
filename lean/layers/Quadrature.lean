import Layers
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Expansion
import GridData

/-! ## GridPair -/
section PartGridPair
noncomputable section
open Set Filter Topology
namespace Whole.Grid
open Transport

private lemma pair_estimate {xs : List ℝ} (hx : ∀ x ∈ xs, 0 < x) (i j : ℕ) :
    coeff xs i * coeff xs j ≤ 2^(i+j) * coeff xs (i+j) := by
  induction xs generalizing i j with
  | nil =>
    cases i <;> cases j <;> simp [coeff,unitSeq]
  | cons x xs ih =>
    have hp := hx x (by simp)
    have ht : ∀ y ∈ xs, 0 < y := fun y hy => hx y (by simp [hy])
    have hn := coeff_nonneg (x::xs) hx
    have hz (a b : ℕ) : coeff (x::xs) a * coeff (x::xs) b ≤
        2^(a+b) * coeff (x::xs) (a+b) := by
      induction a generalizing b with
      | zero =>
        rw [coeff_zero, one_mul,zero_add]
        exact le_mul_of_one_le_left (hn _) (one_le_pow₀ (by norm_num))
      | succ a h1 =>
        induction b with
        | zero =>
          rw [coeff_zero,mul_one,Nat.add_zero]
          exact le_mul_of_one_le_left (hn _) (one_le_pow₀ (by norm_num))
        | succ b h2 =>
          have ha := h1 (b+1)
          have hb := h2
          have hc := ih ht (a+1) (b+1)
          have hg := mul_nonneg (show 0 ≤ x^2 by positivity) (mul_nonneg (hn a) (hn b))
          rw [show a+1+(b+1) = (a+(b+1))+1 by omega]
          rw [show a+1+b = a+(b+1) by omega] at hb
          rw [show a+1+(b+1) = (a+(b+1))+1 by omega] at hc
          have geostep (k : ℕ) : coeff (x::xs) (k+1) = coeff xs (k+1) + x*coeff (x::xs) k := rfl
          rw [geostep a] at hb
          rw [geostep b] at ha
          rw [geostep a,geostep b,geostep (a+(b+1)),pow_succ]
          rw [pow_succ] at hc
          linarith only [mul_le_mul_of_nonneg_left ha hp.le, mul_le_mul_of_nonneg_left hb hp.le, hc, hg]
    exact hz i j

theorem pair_bound {s : ℝ} (hs : 1 < s) (m i j : ℕ) :
    P m s i * P m s j ≤ 2^(i+j) * P m s (i+j) := by
  obtain ⟨xs,_,hx,hl⟩ := P_limit (m := m) hs
  exact le_of_tendsto_of_tendsto' ((hl i).mul (hl j)) ((hl (i+j)).const_mul (2^(i+j)))
    (fun n => pair_estimate (xs := xs n) (fun x h => (hx _ x h).1) _ _)
end Whole.Grid
end
end PartGridPair

/-! ## GridGamma -/
section PartGridGamma
open Complex MeasureTheory Filter Asymptotics Set Topology
open scoped FourierTransform Real
noncomputable section
namespace Whole.Grid

/-- The log-scale quadrature kernel, centered at the denominator 1. -/
def f (x : ℝ) : ℂ := ↑(Real.exp (x/14) / 14 * Real.exp (-Real.exp (x/14)))

theorem transform (w : ℝ) :
    𝓕 f w = Complex.Gamma (1 + ↑(-28*π*w) * I) := by
  let g (x : ℝ) := Real.exp (x/14)
  have he : g '' univ = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x,_,rfl⟩; exact Real.exp_pos _
    intro ht
    exact ⟨Real.log t * 14, trivial, by simp [g,Real.exp_log (show 0 < t from ht)]⟩
  have hd (x : ℝ) (_ : x ∈ univ) :
      HasDerivWithinAt g (Real.exp (x/14)/14) univ x := by
    have h := (((hasDerivAt_id' x).div_const 14).exp).hasDerivWithinAt (s := (univ : Set ℝ))
    simpa only [div_eq_mul_inv,one_mul] using h
  have hi : InjOn g univ := by
    intro x _ y _ he
    exact (div_left_inj' (by norm_num : (14:ℝ) ≠ 0)).mp (Real.exp_injective he)
  rw [Real.fourier_real_eq_integral_exp_smul, Complex.Gamma_eq_integral (by simp),
    Complex.GammaIntegral, ← he, integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ hd hi, setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with x
  have hp := Real.exp_pos (x/14)
  erw [Complex.real_smul]
  simp only [g, f, abs_of_pos (div_pos hp (by norm_num : (0:ℝ)<14)),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
    ← ofReal_log hp.le, Real.log_exp, add_sub_cancel_left,
    smul_eq_mul, ofReal_mul, ofReal_div, ofReal_ofNat]
  push_cast
  ring_nf

theorem gamma_sq {a : ℝ} (ha : 0 < a) :
    ‖Complex.Gamma (1 + (a:ℂ)*I)‖^2 = (π*a) / Real.sinh (π*a) := by
  have han : (a:ℂ)*I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ha.ne') I_ne_zero
  have hs : 0 < Real.sinh (π*a) := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by have := mul_pos Real.pi_pos ha; linarith))) (by norm_num)
  have hsn := ofReal_ne_zero.mpr hs.ne'
  apply Complex.ofReal_injective
  rw [← normSq_eq_norm_sq, ← mul_conj, ← Gamma_conj]
  simp only [map_add,map_one,map_mul,conj_ofReal,conj_I,mul_neg,← sub_eq_add_neg]
  rw [add_comm 1, Gamma_add_one _ han, mul_assoc, Gamma_mul_Gamma_one_sub,
    ← mul_assoc, ← ofReal_mul, sin_mul_I, ← ofReal_sinh]
  push_cast
  rw [ofReal_sinh] at hsn
  field_simp

theorem gamma_abs (a : ℝ) :
    ‖Complex.Gamma (1 + (a:ℂ)*I)‖ = ‖Complex.Gamma (1 + (|a|:ℝ)*I)‖ := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  conv_lhs => rw [← RCLike.norm_conj, ← Gamma_conj]
  simp

end Whole.Grid
end
end PartGridGamma

/-! ## GridBound -/
section PartGridBound
open Complex MeasureTheory Filter Asymptotics Set Topology
open scoped FourierTransform Real
noncomputable section
namespace Whole.Grid

lemma pi_three : 3 < π := by
  have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0:ℝ)<6))
  rw [Real.sin_pi_div_six] at h
  linarith

def ratio : ℝ := (10^53 : ℝ)⁻¹

lemma exp252 : 1008 * (10^106:ℝ) ≤ Real.exp 252 := by
  calc
    _ ≤ (2.718:ℝ) ^ (252:ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (252:ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

lemma exp_lower {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : n * (252:ℝ) ≤ x) :
    4*x*(10^106 : ℝ)^n ≤ Real.exp x := by
  have step : 4*(n * (252:ℝ))*(10^106 : ℝ)^n ≤ Real.exp (n*252) := by
    rw [Real.exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) exp252 n)
    rw [mul_pow]
    have H : 4*(n*(252:ℝ)) ≤ 1008^n := by
      clear hx
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
        rw [pow_succ, Nat.cast_add_one]
        linarith
    exact mul_le_mul_of_nonneg_right H (by positivity)
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.add_one_le_exp (x - n*252)
  have h2 : x ≤ n*252 * Real.exp (x - n*252) := by
    nlinarith [mul_nonneg (show 0 ≤ n*(252:ℝ)-1 by linarith) (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ n*(252:ℝ) by positivity)]
  calc
    _ ≤ 4*(n * (252:ℝ))*(10^106 : ℝ)^n * Real.exp (x-n*252) := by
      convert mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4*(10^106 : ℝ)^n by positivity) using 1 <;> ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, show (n:ℝ)*252+(x-n*252) = x by ring]

lemma freq_bound {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : n * (252:ℝ) ≤ π*a) :
    ‖Complex.Gamma (1 + (a:ℂ)*I)‖ ≤ ratio ^ n := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := pos_of_mul_pos_right (by linarith : 0 < π*a) Real.pi_pos.le
  have hp : 0 < ratio := by unfold ratio; positivity
  have hs : Real.exp (π*a) / 4 ≤ Real.sinh (π*a) := by
    rw [Real.sinh_eq]
    have hn' := Real.exp_le_one_iff.mpr (by linarith : -(π*a) ≤ 0)
    linarith [Real.add_one_le_exp (π*a)]
  have hs' : 0 < Real.sinh (π*a) := lt_of_lt_of_le (by positivity) hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [gamma_sq ha, div_le_iff₀ hs']
  have hh : (ratio^n)^2 = ((10^106:ℝ)^n)⁻¹ := by
    unfold ratio
    rw [← pow_mul, mul_comm n, pow_mul, inv_pow, ← pow_mul, inv_pow]
  rw [hh, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ)<(10^106:ℝ)^n)]
  linarith [exp_lower hn hx]

theorem freq_all (i : ℤ) : ‖𝓕 f (i:ℝ)‖ ≤ ratio ^ i.natAbs := by
  rw [transform,gamma_abs]
  by_cases e : i = 0
  · simp [e]
  apply freq_bound (Int.natAbs_pos.mpr e)
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 28),abs_of_pos Real.pi_pos,
    ← Int.cast_abs, ← Nat.cast_natAbs]
  have hp : 252 ≤ 28 * π^2 := by nlinarith [pi_three]
  nlinarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) i.natAbs)]
end Whole.Grid
end
end PartGridBound

/-! ## GridDecay -/
section PartGridDecay
open Complex MeasureTheory Filter Asymptotics Set Topology
open scoped FourierTransform Real
noncomputable section
namespace Whole.Grid

theorem f_cont : Continuous f := by
  unfold f
  fun_prop

lemma exp_square (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ 4 * Real.exp x := by
  have h : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have e : (Real.exp (x/2))^2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ x/2 by linarith) h 2]

lemma f_decay (x : ℝ) : ‖f x‖ ≤ 1 / (14 * Real.exp (|x|/14)) := by
  rw [f,Complex.norm_real, Real.norm_of_nonneg (by positivity),Real.exp_neg,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num : (0:ℝ)<14)]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    have hy : 2*(x/14) ≤ Real.exp (x/14) := by
      have hu := Real.add_one_le_exp ((x/14)/2)
      have he : (Real.exp ((x/14)/2))^2 = Real.exp (x/14) := by rw [sq,← Real.exp_add,add_halves]
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ x/14/2+1) hu 2, sq_nonneg (x/14/2-1)]
    have hb := Real.exp_le_exp.mpr hy
    rw [two_mul,Real.exp_add] at hb
    nlinarith
  rw [abs_of_nonpos hx, neg_div, Real.exp_neg]
  have hh := Real.one_le_exp_iff.mpr (Real.exp_pos (x/14)).le
  have hn := mul_inv_cancel₀ (Real.exp_pos (x/14)).ne'
  nlinarith

lemma f_bigO : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (56:ℝ)
  filter_upwards [isCompact_singleton.compl_mem_cocompact (s := ({0} : Set ℝ))] with x hx
  have hn : x ≠ 0 := hx
  rw [Real.rpow_neg (abs_nonneg x), Real.rpow_two,Real.norm_of_nonneg (by positivity),
      ← div_eq_mul_inv]
  refine (f_decay x).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [exp_square (|x|/14) (by positivity : (0:ℝ) ≤ |x|/14)]
end Whole.Grid
end
end PartGridDecay

/-! ## GridPoisson -/
section PartGridPoisson
noncomputable section
open Complex MeasureTheory Filter Asymptotics Set Topology
open scoped FourierTransform Real
namespace Whole.Grid
def tol : ℝ := 1/10^52

lemma majorant : Summable (fun i : ℤ => ratio ^ i.natAbs) := by
  have hs := summable_geometric_of_lt_one (show 0 ≤ ratio by norm_num [ratio])
    (by norm_num [ratio])
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  exact ⟨hs,hs⟩

lemma total : (∑' i : ℤ, ratio ^ i.natAbs) ≤ 1 + tol := by
  have hg := hasSum_geometric_of_lt_one (show 0 ≤ ratio by norm_num [ratio]) (by norm_num [ratio])
  have hp := (hg.mul_right ratio).summable
  have hu (n : ℕ) : ((n:ℤ)+1).natAbs = n+1 := by omega
  rw [tsum_of_add_one_of_neg_add_one]
  · simp only [Int.natAbs_neg,hu,Int.natAbs_zero,pow_zero,pow_succ,(hg.mul_right ratio).tsum_eq]
    norm_num [ratio,tol]
  · simpa only [hu,pow_succ] using hp
  · simpa only [Int.natAbs_neg,hu,pow_succ] using hp

lemma poisson (x : ℝ) : ‖(∑' n : ℤ, f (x+n)) - 1‖ ≤ tol := by
  have hF : Summable (fun i : ℤ => 𝓕 f (i:ℝ)) := Summable.of_norm_bounded majorant freq_all
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable f_cont one_lt_two f_bigO hF]
  let g (i : ℤ) := 𝓕 f (i:ℝ) * fourier i (x : UnitAddCircle)
  have hn (i : ℤ) : ‖g i‖ ≤ ratio ^ i.natAbs := by
    have e : ‖fourier i (x : UnitAddCircle)‖ = 1 :=
      (AddCircle.toCircle (i • (x : UnitAddCircle))).norm_coe
    unfold g
    rw [norm_mul,e,mul_one]
    exact freq_all i
  have hs : Summable g := Summable.of_norm_bounded majorant hn
  have hz : g 0 = 1 := by simp [g, transform]
  have hnorm : Summable (fun n => ‖g n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn majorant
  have hu := hnorm.tsum_le_tsum hn majorant
  have hv := hs.sum_add_tsum_compl (s := {0})
  have hw := hnorm.sum_add_tsum_compl (s := {0})
  simp only [Finset.sum_singleton,hz,norm_one] at hv hw
  change ‖(∑' i, g i) - 1‖ ≤ tol
  rw [← hv, add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (hnorm.subtype _)).trans
  linarith [total]
end Whole.Grid
end
end PartGridPoisson

/-! ## GridNode -/
section PartGridNode
open Set
noncomputable section
namespace Whole.Grid

def time (i : ℤ) : ℝ := Real.exp ((i:ℝ)/14)
def elem (c : ℝ) (i : ℤ) := time i / 14 * Real.exp (-(c*time i))
def node (m j : ℕ) (h : ℝ) (i : ℤ) :=
  elem h i * P m (1+time i) j

theorem pos_time (i : ℤ) : 0 < time i := Real.exp_pos _
theorem pos_elem (c : ℝ) (i : ℤ) : 0 < elem c i :=
  mul_pos (div_pos (pos_time i) (by norm_num)) (Real.exp_pos _)

variable {c h : ℝ} {m j : ℕ}

theorem element (hc : 0 < c) : Summable (elem c) ∧
    (1-tol) / c ≤ ∑' i : ℤ, elem c i ∧ (∑' i : ℤ, elem c i) ≤ (1+tol) / c := by
  have eq (i : ℤ) : f (14*Real.log c+i) = ((c * elem c i : ℝ):ℂ) := by
    unfold f elem time
    rw [show (14*Real.log c+i)/14 = Real.log c+i/14 by ring,
      Real.exp_add,Real.exp_log hc]
    congr 1
    ring
  have he := poisson (14*Real.log c)
  simp_rw [eq] at he
  rw [← Complex.ofReal_tsum,tsum_mul_left,← Complex.ofReal_one,← Complex.ofReal_sub,
     Complex.norm_real,Real.norm_eq_abs,abs_le] at he
  have hsmall : tol < 1 := by norm_num [tol]
  have hs : Summable (elem c) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h,mul_zero] at he
    linarith [he.1]
  exact ⟨hs, (div_le_iff₀ hc).mpr (by linarith [he.1]), (le_div_iff₀ hc).mpr (by linarith [he.2])⟩

def atom (h : ℝ) (n : ℕ) (i : ℤ) := (n:ℝ)⁻¹ * elem (h+Real.log n) i

theorem atom_eq {n : ℕ} (h : ℝ) (hn : n ≠ 0) (i : ℤ) :
    atom h n i = elem h i * (n:ℝ)^(-(1+time i)) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero hn)
  rw [atom, neg_add, Real.rpow_add hp, Real.rpow_neg_one, Real.rpow_def_of_pos hp]
  unfold elem
  rw [add_mul,neg_add,Real.exp_add,mul_neg]
  ring

theorem atom_bounds (hh : 0 < h) (n : rough m j) :
    Summable (atom h n.val) ∧ (1-tol) * wt 1 h n.val ≤ ∑' i, atom h n.val i ∧
      (∑' i, atom h n.val i) ≤ (1+tol) * wt 1 h n.val := by
  obtain ⟨hs,hl,hu⟩ := element (add_pos_of_pos_of_nonneg hh (Real.log_natCast_nonneg n.val))
  have hp : 0 ≤ (n.val:ℝ)⁻¹ := by positivity
  refine ⟨hs.mul_left _,?_⟩
  simp only [atom,tsum_mul_left,wt,Real.rpow_neg_one]
  constructor
  · convert mul_le_mul_of_nonneg_left hl hp using 1
    ring
  · convert mul_le_mul_of_nonneg_left hu hp using 1
    ring
end Whole.Grid
end
end PartGridNode

/-! ## GridEnvelope -/
section PartGridEnvelope
noncomputable section
open Set
namespace Whole.Grid
open Small.Six.Zeta

variable {h t : ℝ} {i : ℤ} {m j : ℕ}

lemma pbound (m j : ℕ) (ht : 0 < t) (ht' : t ≤ 1) :
    P m (1+t) j ≤ 1/t + 1 := by
  have hz : Summable (fun n : ℕ => (n:ℝ)^(-(1+t))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have he := raw_sum m j (show 1 < 1+t by linarith)
  rw [← he.tsum_eq]
  refine (he.summable.tsum_le_tsum ?_ hz).trans ?_
  · intro n
    by_cases hn : n ∈ rough m j
    · simp [raw,hn]
    · simp only [raw, indicator_of_notMem hn]
      positivity
  · rw [zeta (t:=t) ⟨ht,ht'⟩]
    exact add_le_add_right (part_range (t:=t) ⟨ht,ht'⟩).2 _

lemma pbound' (m j : ℕ) (ht : 1 ≤ t) : P m (1+t) j ≤ 2 := by
  have h := pbound m j (t:=1) (by norm_num) le_rfl
  norm_num at h
  have ha := raw_sum m j (show 1 < 1+t by linarith)
  have hb := raw_sum m j one_lt_two
  refine le_trans ?_ h
  rw [← ha.tsum_eq, ← hb.tsum_eq]
  apply ha.summable.tsum_le_tsum _ hb.summable
  intro n
  by_cases hn : n ∈ rough m j
  · simp only [raw, indicator_of_mem hn]
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.1.1) (by linarith)
  · simp [raw,hn]

lemma left_point (m : ℕ) (hj : j ≤ 128) (hh : 0 ≤ h) (hi : i ≤ 0) :
    node m j h i ≤ 2^129 / 14 * Real.exp (i/28) := by
  have ht := pos_time i
  have hi' : (i:ℝ) ≤ 0 := by exact_mod_cast hi
  have ht' : time i ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hv := P_pos (m:=m) (lt_add_of_pos_right 1 ht) j
  have he := (pair_bound (lt_add_of_pos_right 1 ht) m j j).trans
    (mul_le_mul_of_nonneg_left (pbound m (j+j) ht ht') (by positivity))
  have h2 : (2:ℝ)^(j+j) ≤ 2^256 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hf := he.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hg : 1 / time i + 1 ≤ 2 / time i := by
    field_simp
    linarith
  have hb := hf.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hc : time i * P m (1+time i) j ≤ 2^129 * Real.exp (i/28) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,show Real.exp (i/28)^2 = time i by rw [sq, ← Real.exp_add,time]; congr 1; ring]
    rw [← sq, ← mul_div_assoc, le_div_iff₀ ht] at hb
    nlinarith only [mul_le_mul_of_nonneg_left hb ht.le, ht]
  have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh ht.le))
  unfold node elem
  linarith only [hc, mul_le_mul_of_nonneg_left hu (mul_pos ht hv).le]

lemma right_point (m j : ℕ) (hh : 0.73 ≤ h) (hi : 84 ≤ i) :
    node m j h i ≤ 2^129 / 14 * Real.exp (-210-((i:ℝ)-84)/28) := by
  have hi' : (84:ℝ) ≤ i := by exact_mod_cast hi
  have e6 : (400:ℝ) ≤ Real.exp 6 := by
    calc
      _ ≤ (2.718:ℝ)^6 := by norm_num
      _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have ht : 400 * (1+((i:ℝ)-84)/14) ≤ time i := by
    rw [time,show (i:ℝ)/14 = 6+((i:ℝ)-84)/14 by ring, Real.exp_add]
    exact mul_le_mul e6 (by linarith [Real.add_one_le_exp (((i:ℝ)-84)/14)])
      (by linarith) (Real.exp_pos _).le
  have ht' : 400 ≤ time i := by linarith
  have hu : time i ≤ Real.exp (0.13*time i) := by
    nlinarith [exp_square (0.13*time i) (by linarith)]
  have hx : time i * Real.exp (-(h*time i)) ≤ Real.exp (-210-((i:ℝ)-84)/28) := by
    refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [pos_time i]
  have hz := pbound' m j (t:=time i) (by linarith)
  unfold node elem
  have hx' := mul_le_mul_of_nonneg_left hz (pos_elem h i).le
  unfold elem at hx'
  linarith only [hx,hx',Real.exp_pos (-210-((i:ℝ)-84)/28)]

end Whole.Grid
end
end PartGridEnvelope

/-! ## GridSeries -/
section PartGridSeries
noncomputable section
open Set
namespace Whole.Grid

variable {h : ℝ} {m j : ℕ}

theorem node_pos (m j : ℕ) (h : ℝ) (i : ℤ) : 0 < node m j h i :=
  mul_pos (pos_elem _ _) (P_pos (lt_add_of_pos_right _ (pos_time i)) _)

theorem grid_sum (m j : ℕ) (hh : 0 < h) : Summable (node m j h) ∧
    (1-tol) * U m j 1 h ≤ ∑' i, node m j h i ∧
    (∑' i, node m j h i) ≤ (1+tol) * U m j 1 h := by
  let a := fun (n : rough m j) i => atom h n.val i
  have nn (n : rough m j) (i : ℤ) : 0 ≤ a n i :=
    mul_nonneg (by positivity : 0 ≤ (n.val:ℝ)⁻¹) (pos_elem _ _).le
  have hw : Summable (fun n : rough m j => wt 1 h n.val) :=
    (baseSum m).converges j le_rfl hh.le
  have hs : Summable (fun n : rough m j => ∑' i, a n i) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg (nn n))
      (fun n => (atom_bounds hh n).2.2) (hw.mul_left (1+tol))
  have hc (i : ℤ) : HasSum (fun n : rough m j => a n i) (node m j h i) := by
    have ht := pos_time i
    have hp : Summable (fun n : rough m j => (n.val:ℝ)^(-(1+time i))) :=
      (Real.summable_nat_rpow.mpr (by linarith : -(1+time i) < -1)).subtype _
    rw [node, Transport.P_subtype]
    have he : (fun n : rough m j => a n i) =
        fun n : rough m j => elem h i * (n.val:ℝ)^(-(1+time i)) :=
      funext fun n => atom_eq h n.property.1.1 i
    rw [he]
    exact hp.hasSum.mul_left _
  have hx := switch_nonneg nn (fun n => (atom_bounds hh n).1.hasSum) hc hs.hasSum
  refine ⟨hx.summable,?_⟩
  rw [hx.tsum_eq, U, mass, ← tsum_subtype, ← tsum_mul_left, ← tsum_mul_left]
  exact ⟨(hw.mul_left _).tsum_le_tsum (fun n => (atom_bounds hh n).2.1) hs,
    hs.tsum_le_tsum (fun n => (atom_bounds hh n).2.2) (hw.mul_left _)⟩
end Whole.Grid
end
end PartGridSeries

/-! ## GridTail -/
section PartGridTail
noncomputable section
open Set
namespace Whole.Grid

def window := Finset.Icc (-5880:ℤ) 84
def grid (m j : ℕ) (h : ℝ) := ∑ i ∈ window, node m j h i
def major (i : ℤ) := tol/29 * (28/29:ℝ)^i.natAbs

lemma upper_constant : (2:ℝ)^129 / 14 * Real.exp (-210) ≤ tol/29 := by
  have h : (2:ℝ)^129*29*10^52 ≤ 14 * Real.exp 210 := by
    calc
      _ ≤ 14 * (2.718:ℝ) ^ 210 := by norm_num
      _ ≤ 14 * (Real.exp 1)^210 := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg,tol]
  field_simp
  linarith

lemma decay_grid (z : ℤ) : 2^129 / 14 * Real.exp (-210-(z.natAbs:ℝ)/28) ≤ major z := by
  have he : Real.exp (-(1/28:ℝ)) ≤ 28/29 := by
    rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp (1/28)]
  rw [major,sub_eq_add_neg,Real.exp_add,← mul_assoc,
    show -((z.natAbs:ℝ)/28) = z.natAbs * (-(1/28:ℝ)) by ring,Real.exp_nat_mul]
  exact mul_le_mul upper_constant (pow_le_pow_left₀ (by positivity) he _)
    (by positivity) (by unfold tol; positivity)

lemma geo_sum : Summable major ∧ ∑' i, major i ≤ 2 * tol := by
  have hg := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 28/29 by norm_num) (by norm_num)
  have hp := (hg.mul_right (28/29)).mul_left (tol/29)
  have hu (n : ℕ) : ((n:ℤ)+1).natAbs = n+1 := by omega
  constructor
  · unfold major
    rw [summable_int_iff_summable_nat_and_neg]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact ⟨(hg.mul_left _).summable,(hg.mul_left _).summable⟩
  · rw [tsum_of_add_one_of_neg_add_one]
    · simp only [major,Int.natAbs_neg,hu,Int.natAbs_zero,pow_zero,pow_succ,hp.tsum_eq]
      norm_num [tol]
    · simpa only [major,hu,pow_succ] using hp.summable
    · simpa only [major,Int.natAbs_neg,hu,pow_succ] using hp.summable

def outside := (↑window : Set ℤ)ᶜ
def index (i : outside) : ℤ := if i.val < 0 then i.val+5880 else i.val-84

lemma off (i : outside) : i.val < -5880 ∨ 84 < i.val := by
  have hi := i.property
  simp only [outside,mem_compl_iff,Finset.mem_coe,window,Finset.mem_Icc] at hi
  omega

lemma inj : Function.Injective index := by
  intro a b he
  have := off a
  have := off b
  apply Subtype.ext
  unfold index at he
  split_ifs at he <;> omega

variable {h : ℝ} {j : ℕ}
lemma outside_bound (m : ℕ) (hj : j ≤ 128) (hh : 0.73 ≤ h) (i : outside) :
    node m j h i.val ≤ major (index i) := by
  refine le_trans ?_ (decay_grid _)
  rcases off i with hi|hi
  · have e : ((index i).natAbs:ℝ) = -(i.val:ℝ)-5880 := by
      have hz : ((index i).natAbs:ℤ) = -i.val-5880 := by unfold index; split <;> omega
      rw [← Int.cast_natCast,hz]
      push_cast
      rfl
    rw [e,show -210-(-(i.val:ℝ)-5880)/28 = i.val/28 by ring]
    exact left_point m hj (by linarith) (by omega)
  · have e : ((index i).natAbs:ℝ) = (i.val:ℝ)-84 := by
      have hz : ((index i).natAbs:ℤ) = i.val-84 := by unfold index; split <;> omega
      rw [← Int.cast_natCast,hz]
      push_cast
      rfl
    rw [e]
    exact right_point m j hh hi.le

theorem truncation (m : ℕ) (hj : j ≤ 128) (hh : 0.73 ≤ h) :
    (1-tol) * U m j 1 h ≤ grid m j h + 2*tol ∧ grid m j h ≤ (1+tol) * U m j 1 h := by
  obtain ⟨hs,hl,hu⟩ := grid_sum m j (by linarith : 0 < h)
  have ht := ((hs.subtype outside).tsum_le_tsum_of_inj index inj
    (fun a _ => by unfold major tol; positivity) (outside_bound m hj hh) geo_sum.1).trans geo_sum.2
  have he := hs.sum_add_tsum_compl (s:=window)
  have hn : 0 ≤ ∑' i : outside, node m j h i.val := tsum_nonneg fun i => (node_pos _ _ _ _).le
  change grid m j h + (∑' i : outside, node m j h i.val) = _ at he
  constructor <;> linarith
end Whole.Grid
end
end PartGridTail

/-! ## GridChecks -/
section PartGridChecks
namespace Whole.Grid

def L (i : ℕ) := center (2*i)
def H (i : ℕ) := center (2*i+1)

def Check (i j : ℕ) : Prop :=
  L i j ≤ 2*scale ∧ H i j ≤ 2*scale ∧
  (i < 8 →
    5*10^45 + 10^16 + 2 < L i (i+1) ∧ H i i + 10^16 + 2 < 5*10^45 ∧
    (i+1 < j → L i j + 4 < L i (i+1)) ∧
    (i < j → H i i + 4 < H i j)) ∧
  (8 ≤ i → (i = 8 → 8 ≤ j) → j < 128 →
      L i (j+1) + 4 < L i j ∧ H i j + 4 < H i (j+1))

instance (i j : ℕ) : Decidable (Check i j) := by unfold Check; infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem checks :
    (List.range 11).all (fun i => (List.range 129).all (fun j => decide (Check i j))) = true := by
  decide +kernel

theorem checked {i j : ℕ} (hi : i < 11) (hj : j ≤ 128) : Check i j :=
  of_decide_eq_true ((List.all_eq_true.mp
    (List.all_eq_true.mp checks i (List.mem_range.mpr hi))) j (List.mem_range.mpr (by omega)))

end Whole.Grid
end PartGridChecks

/-! ## GridSigns -/
section PartGridSigns
noncomputable section
namespace Whole.Grid
open Small

/-- Only the evaluation of the finite sums. All comparison margins and
the passage to infinite sums are proved below. -/
def Enclosed (m i : ℕ) (l u : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 128 →
    |(scale:ℝ) * grid m j l - (L i j:ℝ)| ≤ 1 ∧
    |(scale:ℝ) * grid m j u - (H i j:ℝ)| ≤ 1

def band (m : ℕ) := if m = 3 then 8 else if m = 5 then 9 else 10

structure Evaluations : Prop where
  short : ∀ i : ℕ, i < 8 → Enclosed 3 i (initial i) (initial i + 0.69)
  long : ∀ m : ℕ, Cutoff m → Enclosed m (band m) (lo m) (hi m)

variable {h u l : ℝ} {m j i c : ℕ}

lemma scaled (hj : j ≤ 128) (hh : 0.73 ≤ h) (hc : c ≤ 2*scale)
    (he : |(scale:ℝ)*grid m j h - (c:ℝ)| ≤ 1) :
    |(scale:ℝ)*U m j 1 h - (c:ℝ)| ≤ 2 := by
  obtain ⟨hl,hu⟩ := truncation m hj hh
  obtain ⟨ha,hb⟩ := abs_le.mp he
  have hd := Nat.cast_le (α:=ℝ) |>.mpr hc
  unfold scale at ha hb hd ⊢
  unfold tol at hl hu
  push_cast at ha hb hd ⊢
  rw [abs_le]
  constructor <;> linarith only [hl,hu,ha,hb,hd,Nat.cast_nonneg (α:=ℝ) c]

lemma compare {v w : ℝ} {a b : ℕ} (ha : |(scale:ℝ)*v - (a:ℝ)| ≤ 2)
    (hb : |(scale:ℝ)*w - (b:ℝ)| ≤ 2) (hab : a + 4 < b) : v < w := by
  have hp : 0 < (scale:ℝ) := by unfold scale; positivity
  have he : (a:ℝ)+4 < b := by exact_mod_cast hab
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,he]

lemma long_signs (he : Evaluations) (hm : Cutoff m) (hj : first m ≤ j) (hk : j < 128) :
    U m (j+1) 1 (lo m) < U m j 1 (lo m) ∧ U m j 1 (hi m) < U m (j+1) 1 (hi m) := by
  have hm' : 8 ≤ band m ∧ band m < 11 ∧ (band m = 8 → 8 ≤ j) ∧
      0.73 ≤ lo m ∧ 0.73 ≤ hi m := by
    rcases hm with rfl|rfl|rfl <;> norm_num [band,first,lo,hi] at hj ⊢
    assumption
  obtain ⟨ha,hb,hc,hd,hf⟩ := hm'
  have he' := he.long m hm
  have hx := checked hb hk.le
  have hy := checked hb (show j+1 ≤ 128 from hk)
  obtain ⟨hl,hu⟩ := hx.2.2.2 ha hc hk
  exact ⟨compare (scaled hk hd hy.1 (he' _ hk).1) (scaled hk.le hd hx.1 (he' _ hk.le).1) hl,
    compare (scaled hk.le hf hx.2.1 (he' _ hk.le).2) (scaled hk hf hy.2.1 (he' _ hk).2) hu⟩

theorem signs (he : Evaluations) : FiniteSigns := by
  refine ⟨fun _ hm _ hj hk => long_signs he hm hj hk, ?_⟩
  intro i hi
  have hi' : i < 11 := by omega
  have hl := (initial_bounds hi).1
  have hu : 0.73 ≤ initial i + 0.69 := by linarith
  have hL (j : ℕ) (hj : j ≤ 128) := scaled hj hl (checked hi' hj).1 ((he.short i hi) j hj).1
  have hH (j : ℕ) (hj : j ≤ 128) := scaled hj hu (checked hi' hj).2.1 ((he.short i hi) j hj).2
  have ha := hL (i+1) (by omega)
  have hb := hH i (by omega)
  obtain ⟨hc,hd,_⟩ := (checked hi' (j:=0) (by decide)).2.2.1 hi
  refine ⟨?_,?_,fun j hj hk => compare (hL j hk) ha (((checked hi' hk).2.2.1 hi).2.2.1 hj),
      fun j hj hk => compare hb (hH j hk) (((checked hi' hk).2.2.1 hi).2.2.2 hj)⟩
  · have hw := Nat.cast_lt (α:=ℝ) |>.mpr hc
    have hv := (abs_le.mp ha).1
    unfold scale at hv
    unfold margin
    push_cast at hw hv
    linarith only [hw,hv]
  · have hw := Nat.cast_lt (α:=ℝ) |>.mpr hd
    have hv := (abs_le.mp hb).2
    unfold scale at hv
    unfold margin
    push_cast at hw hv
    linarith only [hw,hv]
end Whole.Grid
end
end PartGridSigns
