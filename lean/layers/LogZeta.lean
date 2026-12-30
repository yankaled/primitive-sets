import Expansion
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! ## GridEuler -/
section PartGridEuler
/-! Logarithmic prime power expansion. We obtain absolute convergence
from the positive real Euler product before interchanging the sums. -/
noncomputable section
open Real Set Filter Topology
namespace Whole.Grid
open Small.Six
variable {s : ℝ}

def logZeta (s : ℝ) := Real.log (∑' n : ℕ, (n:ℝ)^(-s))

lemma scaled_gt {i : ℕ} (hs : 1 < s) (hi : 1 ≤ i) : 1 < i*s := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  exact hs.trans_le (le_mul_of_one_le_left (by linarith) hi')

lemma prime_layer {n : ℕ} : n ∈ rough 2 1 ↔ n.Prime := by
  constructor
  · intro hn
    obtain ⟨p,a,hp,rfl,ha⟩ := Last.split_rank (j:=0) hn.1
    rwa [Last.one_of_rank ha,mul_one]
  · intro hp
    exact ⟨⟨hp.ne_zero,by simp [rank,Nat.primeFactorsList_prime hp]⟩,fun _ he _ => he.two_le⟩

def primePower (s : ℝ) (u : ℕ × ℕ) := raw 2 1 u.1 (u.2 * s) / (u.2:ℝ)

lemma log_primes (hs : 1 < s) (p : ℕ) :
    HasSum (fun i => primePower s (p,i)) (logAtom 2 p 1 (s-1)) := by
  by_cases hp : p.Prime
  case neg =>
    simp [logAtom,atom,hp,primePower,raw,prime_layer]
  obtain ⟨h0,h1⟩ := prime_pow_unit hs hp
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,primePower,raw,Set.indicator_of_mem (prime_layer.mpr hp),
    Nat.cast_zero,div_zero,sub_zero,logAtom,atom,if_pos hp.two_le,if_pos hp,y,one_mul,
    show 1+(s-1)=s by ring,Nat.cast_add,Nat.cast_one]
  apply (Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_pos h0).trans_lt h1)).congr_fun
  intro i
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  push_cast
  ring_nf

lemma euler (hs : 1 < s) :
    HasSum (fun i : ℕ => P 2 (i*s) 1 / (i:ℝ)) (logZeta s) := by
  have ht : 0 < s-1 := by linarith
  have h := logS_sum 2 (right_mem_Icc.mpr zero_le_one) ht
  rw [S_two ht,show 1+(s-1)=s by ring] at h
  have hn : 0 ≤ primePower s := fun _ => div_nonneg (raw_nn ..) (Nat.cast_nonneg _)
  have hd : Summable (primePower s) := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun p => (log_primes hs p).summable,?_⟩
    simp only [(log_primes hs _).tsum_eq]
    exact h.summable
  have he : HasSum (primePower s) (logZeta s) := by
    rw [hd.hasSum_iff,hd.tsum_prod]
    simp only [(log_primes hs _).tsum_eq]
    exact h.tsum_eq
  apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr he).prod_fiberwise
  intro i
  by_cases hi : i = 0
  · simp [hi,primePower]
  exact (raw_sum 2 1 (scaled_gt hs (Nat.one_le_iff_ne_zero.mpr hi))).div_const (i:ℝ)

lemma logZeta_nn (hs : 1 < s) : 0 ≤ logZeta s := by
  rw [← (euler hs).tsum_eq]
  exact tsum_nonneg fun i => div_nonneg (tsum_nonneg (fun n => raw_nn 2 1 n (i*s)))
    (Nat.cast_nonneg _)

lemma logZeta_bound {a : ℕ} (ha : 2 ≤ a) (hs : (a:ℝ) ≤ s) :
    logZeta s ≤ 3 * ((1:ℝ)/2)^a := by
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have hs' : 1 < s := by linarith
  let f := fun n : ℕ => (n:ℝ)^(-s)
  let d := (1/2:ℝ)^a
  have hd : 0 ≤ d := by unfold d; positivity
  have hb (n : ℕ) (hn : 2 ≤ (n:ℝ)) : f n ≤ d*4/(n:ℝ)^2 := by
    have hn' : 0 < (n:ℝ) := by linarith
    unfold f d
    rw [show -s = (2-s) + -2 by ring,Real.rpow_add hn']
    have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by linarith : 2-s ≤ 0)
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) (by linarith : 2-s ≤ 2-a)
    refine (mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hn'.le _)).trans_eq ?_
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg hn'.le,
      Real.rpow_natCast,Real.rpow_two,Real.rpow_two,div_pow]
    ring
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  let u := fun n : ℕ => d*4/((n:ℝ)+2)
  have ht : (∑' i, f (i+3)) ≤ d*2 := by
    apply le_of_tendsto ((summable_nat_add_iff 3).mpr hf).hasSum.tendsto_sum_nat
    refine Eventually.of_forall fun N => ?_
    have hc (i : ℕ) : f (i+3) ≤ u i - u (i+1) := by
      apply (hb _ (by push_cast; linarith : 2 ≤ ((i+3:ℕ):ℝ))).trans
      unfold u
      push_cast
      rw [show (i:ℝ)+1+2 = i+3 by ring]
      field_simp
      linarith
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_range_sub']
    exact (sub_le_self _ (by unfold u; positivity)).trans_eq (by norm_num [u]; ring)
  have hpos := hf.tsum_pos (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) 1 (by simp [f])
  apply (Real.log_le_sub_one_of_pos hpos).trans
  rw [← hf.sum_add_tsum_nat_add 3]
  have h0 : f 0 = 0 := by unfold f; rw [Nat.cast_zero,Real.zero_rpow (by linarith : -s ≠ 0)]
  have h1 : f 1 = 1 := by simp [f]
  have h2 := hb 2 (by norm_num)
  norm_num [Finset.sum_range_succ,h0,h1] at h2 ⊢
  change 1 + f 2 + (∑' i, f (i+3)) ≤ 3*d + 1
  linarith

end Whole.Grid
end
end PartGridEuler

/-! ## GridMobius -/
section PartGridMobius
/-! Prime zeta by Möbius inversion. Order the absolutely convergent
double series by the product of its two indices, then apply μ * 1 = ε.
The grid certificate omits terms whose frequency exceeds 224. -/
noncomputable section
open Real Set Filter Topology
namespace Whole.Grid
variable {s : ℝ}

/-- One term in the inversion of log zeta. At index 0 the term vanishes. -/
def mobTerm (s : ℝ) (i : ℕ) := (ArithmeticFunction.moebius i : ℝ) * logZeta (i*s) / i
def mobSum (j : ℕ) (t : ℝ) := ∑ i ∈ Finset.Icc 1 (224/j), mobTerm (j*(1+t)) i
def powers (s : ℝ) (n : ℕ) := P 2 (n*s) 1 / (n:ℝ)
def pairPower (s : ℝ) (a : ℕ × ℕ) := powers s (a.1*a.2)
def pairTerm (s : ℝ) (a : ℕ × ℕ) :=
  (ArithmeticFunction.moebius a.1:ℝ) * pairPower s a

lemma pair_row (hs : 1 < s) (i : ℕ) :
    HasSum (fun j => pairPower s (i,j)) (logZeta (i*s)/i) := by
  by_cases hi : i = 0
  · simp [hi,pairPower,powers]
  apply ((euler (scaled_gt hs (Nat.one_le_iff_ne_zero.mpr hi))).div_const i).congr_fun
  intro j
  simp only [pairPower,powers,Nat.cast_mul]
  ring_nf

lemma pair_nn (s : ℝ) : 0 ≤ pairPower s :=
  fun _ => div_nonneg (tsum_nonneg (fun _ => raw_nn ..)) (Nat.cast_nonneg _)

lemma logZeta_freq {i : ℕ} (hs : 1 < s) (hi : 2 ≤ i) :
    ‖logZeta (i*s)/i‖ ≤ 3 * ((1:ℝ)/2)^i := by
  have h1 : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
  have hn := logZeta_nn (scaled_gt hs (show 1 ≤ i by omega))
  rw [Real.norm_of_nonneg (div_nonneg hn (Nat.cast_nonneg i))]
  exact (div_le_self hn h1).trans (logZeta_bound hi
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hs.le))

lemma mu_bound (i : ℕ) : ‖(ArithmeticFunction.moebius i:ℝ)‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=i))

lemma pair_sum (hs : 1 < s) : Summable (pairTerm s) := by
  have hp : Summable (pairPower s) := by
    apply (summable_prod_of_nonneg (pair_nn s)).mpr
    refine ⟨fun i => (pair_row hs i).summable,?_⟩
    simp only [(pair_row hs _).tsum_eq]
    apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left 3).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 2] with i hi
    exact logZeta_freq hs hi
  apply hp.of_norm_bounded
  intro a
  rw [pairTerm,norm_mul,Real.norm_of_nonneg (show 0 ≤ pairPower s a from pair_nn s a)]
  exact mul_le_of_le_one_left (pair_nn s a) (mu_bound a.1)

lemma mu_cancel (n : ℕ) : (∑ a ∈ n.divisorsAntidiagonal,
    (ArithmeticFunction.moebius a.1:ℝ)) = if n = 1 then 1 else 0 := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.mul_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply,ArithmeticFunction.natCoe_apply] at he
  rw [← he]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hne := (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha)).ne'
  simp [ArithmeticFunction.zeta_apply,hne]

lemma pair_column (s : ℝ) (n : ℕ) :
    (∑' a : ↥((fun a : ℕ × ℕ => a.1*a.2) ⁻¹' {n}), pairTerm s a)
      = if n = 1 then P 2 s 1 else 0 := by
  let g := fun a : ℕ × ℕ => a.1*a.2
  rw [tsum_subtype]
  have he : (g ⁻¹' {n}).indicator (pairTerm s) =
      (↑n.divisorsAntidiagonal:Set (ℕ × ℕ)).indicator
        (fun a => (ArithmeticFunction.moebius a.1:ℝ)*powers s n) := by
    ext1 a
    by_cases hn : a.1*a.2 = n
    · by_cases hn' : n = 0
      · subst hn'
        simp [g,pairTerm,pairPower,hn,powers]
      have hmem : a ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hn,hn'⟩
      simp [g,pairTerm,pairPower,hn,hmem]
    have hmem : a ∉ n.divisorsAntidiagonal :=
      fun h => hn (Nat.mem_divisorsAntidiagonal.mp h).1
    simp [g,hn,hmem]
  rw [he,← tsum_subtype,Finset.tsum_subtype' n.divisorsAntidiagonal (fun a => (ArithmeticFunction.moebius a.1:ℝ)*powers s n),← Finset.sum_mul,mu_cancel]
  by_cases h : n = 1 <;> simp [h,powers]

theorem mobius (hs : 1 < s) : HasSum (mobTerm s) (P 2 s 1) := by
  have hp := (pair_sum hs).hasSum
  have h := hp.tsum_fiberwise (fun a : ℕ × ℕ => a.1*a.2)
  have he : (∑' a, pairTerm s a) = P 2 s 1 := by
    rw [← h.tsum_eq]
    simp only [pair_column]
    simp
  rw [← he]
  apply hp.prod_fiberwise
  intro i
  rw [mobTerm,mul_div_assoc]
  exact (pair_row hs i).mul_left (ArithmeticFunction.moebius i:ℝ)

lemma omitted_freq {j B : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    n + (B+1) ≤ (n + (B/j+1))*j := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right n hj)
    (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hj)

lemma omitted_bound {j B : ℕ} {t : ℝ} (hj : 1 ≤ j) (ht : 0 < t) (hB : 1 ≤ B) (n : ℕ) :
    ‖mobTerm (j*(1+t)) (n+(B/j+1))‖ ≤ 3*((1:ℝ)/2)^(B+1) * ((1:ℝ)/2)^n := by
  let i := n+(B/j+1)
  have hu : 1 ≤ i := Nat.le_trans (show 1 ≤ B/j+1 from Nat.succ_pos _) (Nat.le_add_left _ _)
  have hv : (1:ℝ) ≤ i := by exact_mod_cast hu
  have hk := omitted_freq (B:=B) hj n
  have hs := scaled_gt (scaled_gt (show 1 < 1+t by linarith) hj) hu
  have hn := logZeta_nn hs
  have he : (↑(n+(B+1)):ℝ) ≤ i*(j*(1+t)) := by
    rw [← mul_assoc]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+t))
    exact_mod_cast hk
  rw [mobTerm,mul_div_assoc,norm_mul,Real.norm_of_nonneg (div_nonneg hn (Nat.cast_nonneg i))]
  apply (mul_le_of_le_one_left (div_nonneg hn (Nat.cast_nonneg i)) (mu_bound i)).trans
  apply (div_le_self hn hv).trans
  apply (logZeta_bound (by omega : 2 ≤ n+(B+1)) he).trans_eq
  rw [pow_add]
  ring

theorem mob_abs_tail {j B : ℕ} {t : ℝ} (hj : 1 ≤ j) (ht : 0 < t) (hB : 1 ≤ B) :
    (∑' n : ℕ, ‖mobTerm (j*(1+t)) (n+(B/j+1))‖) ≤ 3/(2:ℝ)^B := by
  let f := mobTerm (j*(1+t))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (3*((1:ℝ)/2)^(B+1))
  have hb (n : ℕ) : ‖f (n+(B/j+1))‖ ≤ 3*((1:ℝ)/2)^(B+1) * ((1:ℝ)/2)^n :=
    omitted_bound hj ht hB n
  have hn := hg.summable.of_nonneg_of_le (fun n => norm_nonneg (f (n+(B/j+1)))) hb
  refine (hn.tsum_le_tsum hb hg.summable).trans_eq ?_
  rw [hg.tsum_eq,pow_succ,div_pow]
  ring

theorem mob_trunc {j B : ℕ} {t : ℝ} (hj : 1 ≤ j) (ht : 0 < t) (hB : 1 ≤ B) :
    |P 2 (j*(1+t)) 1 - ∑ i ∈ Finset.Icc 1 (B/j), mobTerm (j*(1+t)) i| ≤ 3/(2:ℝ)^B := by
  let f := mobTerm (j*(1+t))
  have h := mobius (scaled_gt (show 1 < 1+t by linarith) hj)
  have hs : HasSum f (P 2 (j*(1+t)) 1) := h
  have he : (∑ i ∈ Finset.Icc 1 (B/j), f i) = ∑ i ∈ Finset.range (B/j+1), f i := by
    have h0 : f 0 = 0 := by simp [f,mobTerm]
    have hE : Finset.Icc 1 (B/j) = (Finset.range (B/j+1)).erase 0 := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_erase,Finset.mem_range]
      omega
    rw [hE,← Finset.sum_erase_add _ f (show 0 ∈ Finset.range (B/j+1) by simp),h0,add_zero]
  rw [show mobTerm (j*(1+t)) = f by rfl,he,← ((hasSum_nat_add_iff' (B/j+1)).mpr hs).tsum_eq,
    ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (((hasSum_nat_add_iff' (B/j+1)).mpr hs).summable.norm)).trans ?_
  exact mob_abs_tail hj ht hB

theorem mob_error {j : ℕ} {t : ℝ} (hj : 1 ≤ j) (ht : 0 < t) :
    |P 2 (j*(1+t)) 1 - mobSum j t| ≤ 3/(2:ℝ)^224 :=
  mob_trunc hj ht (by decide : 1 ≤ 224)

end Whole.Grid
end
end PartGridMobius

/-! ## GridEulerPole -/
section PartGridEulerPole
/-! The x < -120 branch of rank_series. Bound the displacement of
log zeta at integer frequencies, and remove the pole at frequency one. -/
noncomputable section
open Real Set Filter Topology
namespace Whole.Grid
open Small.Six
variable {s u x : ℝ}

lemma pseries_change (hs : 2 ≤ s) (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (n:ℝ)^(-s) - (n:ℝ)^(-(s+u)) ∧
    (n:ℝ)^(-s) - (n:ℝ)^(-(s+u)) ≤ u*(n:ℝ)^(-(3/2:ℝ)) := by
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,Real.zero_rpow (by linarith : -s ≠ 0),
      Real.zero_rpow (by linarith : -(s+u) ≠ 0), sub_zero]
    exact ⟨le_rfl,by positivity⟩
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl : log n ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    have h := Real.add_one_le_exp (log n * (1/2) - log 2)
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
    linarith [Real.log_two_lt_d9]
  refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)), ?_⟩
  have hv : 1-(n:ℝ)^(-u) ≤ u*(n:ℝ)^(1/2:ℝ) := by
    rw [Real.rpow_def_of_pos hp (-u)]
    linarith [Real.add_one_le_exp (log n * -u), mul_le_mul_of_nonneg_left hl hu]
  have h1 := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -s ≤ -(2:ℝ))
  rw [show -(s+u) = -s + -u by ring,Real.rpow_add hp,← mul_one_sub]
  refine (mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hp.le _)).trans ?_
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u*(n:ℝ)^(1/2:ℝ))).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hp,show -(2:ℝ)+1/2= -(3/2:ℝ) by norm_num]

lemma logZeta_change (hs : 2 ≤ s) (hu : 0 ≤ u) :
    |logZeta (s+u) - logZeta s| ≤ 3*u := by
  let f := fun n : ℕ => (n:ℝ)^(-s)
  let g := fun n : ℕ => (n:ℝ)^(-(s+u))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hg : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have h1 : 1 ≤ ∑' n, g n := by
    have h := hg.le_tsum 1 (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simpa [g] using h
  have hgf : (∑' n, g n) ≤ ∑' n, f n :=
    hg.tsum_le_tsum (fun n => sub_nonneg.mp (pseries_change hs hu n).1) hf
  have hpos := zero_lt_one.trans_le h1
  have hd : (∑' n, f n) - (∑' n, g n) ≤ 3*u := by
    rw [← hf.tsum_sub hg]
    have hb := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left u
    apply ((hf.sub hg).tsum_le_tsum (fun n => (pseries_change hs hu n).2) hb).trans
    rw [tsum_mul_left,mul_comm 3]
    exact mul_le_mul_of_nonneg_left Zeta.pseries_bound hu
  change |log (∑' n, g n) - log (∑' n, f n)| ≤ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hpos hgf)),
    ← log_div (hpos.trans_le hgf).ne' hpos.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (hpos.trans_le hgf) hpos)).trans
  rw [div_sub_one hpos.ne']
  exact (div_le_self (sub_nonneg.mpr hgf) h1).trans hd

theorem logZeta_pole (hx : x ≤ 0) : |logZeta (1+Real.exp x) + x| ≤ Real.exp x := by
  have ht : Real.exp x ∈ Ioc (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr hx⟩
  obtain ⟨hl,hu,_⟩ := Zeta.log_bounds ht
  have he : Real.log (Zeta.Z (Real.exp x)) = logZeta (1+Real.exp x) + x := by
    rw [Zeta.log_pos_axis ht,← S_two ht.1,
      Real.log_mul ht.1.ne' (S_pos 2 (right_mem_Icc.mpr zero_le_one) ht.1).ne',
      S_two ht.1,Real.log_exp,add_comm]
    rfl
  rw [← he,abs_of_nonneg hl]
  exact hu

theorem logZeta_integer {j : ℕ} (hj : 2 ≤ j) (hx : x ≤ -120) :
    |logZeta (j*(1+Real.exp x)) - logZeta j| ≤ 3*j*Real.exp (-120) := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  rw [mul_add,mul_one]
  apply (logZeta_change hj' (by positivity : 0 ≤ (j:ℝ)*Real.exp x)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity)

end Whole.Grid
end
end PartGridEulerPole

/-! ## GridMobiusEval -/
section PartGridMobiusEval
/-! Propagate log-zeta enclosures through the finite Möbius sum.
Use the same truncation and pole radii as rank_series. -/
noncomputable section
open Real
namespace Whole.Grid

def mobEval (j : ℕ) (v : ℕ → ℝ) :=
  ∑ i ∈ Finset.Icc 1 (224/j), (ArithmeticFunction.moebius i:ℝ) * v (i*j) / i
def mobWidth (j : ℕ) (e : ℕ → ℝ) :=
  ∑ i ∈ Finset.Icc 1 (224/j), |(ArithmeticFunction.moebius i:ℝ)| * e (i*j) / i

def mobRadius (j : ℕ) (e : ℕ → ℝ) := 3/(2:ℝ)^224 + mobWidth j e

theorem mob_sum_eval {j : ℕ} {t : ℝ} {v e : ℕ → ℝ} (hj : 1 ≤ j)
    (hv : ∀ k : ℕ, 1 ≤ k → k ≤ 224 → |logZeta (k*(1+t)) - v k| ≤ e k) :
    |mobSum j t - mobEval j v| ≤ mobWidth j e := by
  rw [mobSum,mobEval,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun i hi => ?_)
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have he := hv (i*j) (Nat.mul_pos hl hj) ((Nat.mul_le_mul_right j hu).trans
    (Nat.div_mul_le_self 224 j))
  rw [mobTerm,← sub_div,← mul_sub,abs_div,abs_mul,show |(i:ℝ)| = (i:ℝ) from abs_of_nonneg (Nat.cast_nonneg i)]
  rw [Nat.cast_mul,mul_assoc] at he
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (Nat.cast_nonneg i)

theorem mob_eval {j : ℕ} {t : ℝ} {v e : ℕ → ℝ} (hj : 1 ≤ j) (ht : 0 < t)
    (hv : ∀ k : ℕ, 1 ≤ k → k ≤ 224 → |logZeta (k*(1+t)) - v k| ≤ e k) :
    |P 2 (j*(1+t)) 1 - mobEval j v| ≤ mobRadius j e := by
  refine (abs_sub_le _ (mobSum j t) _).trans (add_le_add (mob_error hj ht) ?_)
  exact mob_sum_eval hj hv

def poleValue (x : ℝ) (k : ℕ) : ℝ := if k = 1 then -x else logZeta k
def poleRadius (x : ℝ) (k : ℕ) : ℝ := if k = 1 then Real.exp x else 3*k*Real.exp (-120)

theorem mob_sum_pole {j : ℕ} {x : ℝ} (hj : 1 ≤ j) (hx : x ≤ -120) :
    |mobSum j (Real.exp x) - mobEval j (poleValue x)| ≤ mobWidth j (poleRadius x) := by
  apply mob_sum_eval hj
  intro k hk _
  by_cases h : k = 1
  · rw [poleValue,poleRadius,if_pos h,if_pos h,h,Nat.cast_one,one_mul,sub_neg_eq_add]
    exact logZeta_pole (by linarith)
  rw [poleValue,poleRadius,if_neg h,if_neg h]
  exact logZeta_integer (by omega) hx

theorem mob_eval_pole {j : ℕ} {x : ℝ} (hj : 1 ≤ j) (hx : x ≤ -120) :
    |P 2 (j*(1+Real.exp x)) 1 - mobEval j (poleValue x)| ≤ mobRadius j (poleRadius x) :=
  (abs_sub_le _ (mobSum j (Real.exp x)) _).trans
    (add_le_add (mob_error hj (Real.exp_pos x)) (mob_sum_pole hj hx))

end Whole.Grid
end
end PartGridMobiusEval
