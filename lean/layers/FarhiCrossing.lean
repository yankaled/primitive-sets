import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-! ## FarhiBasic -/
section PartFarhiBasic
noncomputable section
open Finset Set Filter Topology
namespace Farhi

def Primitive (A : Set ℕ) : Prop :=
  (∀ n ∈ A, 2 ≤ n) ∧ ∀ m ∈ A, ∀ n ∈ A, m ∣ n → m = n

def primes : Set ℕ := {p | Nat.Prime p}

def w (h : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ) * (Real.log (n : ℝ) + h))

def F (h : ℝ) (A : Set ℕ) : ℝ := ∑' n : A, w h n.val

def piSum (h : ℝ) : ℝ := F h primes

theorem primes_primitive : Primitive primes :=
  ⟨fun _ hp => Nat.Prime.two_le hp, fun _ hp _ hq hd =>
    ((Nat.Prime.dvd_iff_eq hq (Nat.Prime.ne_one hp)).mp hd).symm⟩

theorem log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)

theorem w_pos {h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : 2 ≤ n) : 0 < w h n := by
  have hlog := log_pos hn
  have hn' : 0 < n := by omega
  unfold w
  positivity

theorem w_anti {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) {n : ℕ} (hn : 2 ≤ n) :
    w u n ≤ w h n := by
  have hlog := log_pos hn
  have hn' : 0 < n := by omega
  unfold w
  gcongr

theorem w_strictAnti {h u : ℝ} (hh : 0 ≤ h) (hu : h < u) {n : ℕ} (hn : 2 ≤ n) :
    w u n < w h n := by
  have hlog := log_pos hn
  have hn' : 0 < n := by omega
  unfold w
  gcongr

end Farhi
end
end PartFarhiBasic

/-! ## FarhiPrime -/
section PartFarhiPrime
/-!
# The prime series at nonnegative shifts

On `2 ^ k ≤ p < 2 ^ (k + 1)`, the ratio of `w 0 p` to `log p` is at most
`1 / (2 ^ k * (k * log 2)^2)`. The primorial bound controls the sum of
`log p` in the block. Thus a convergent multiple of the reciprocal-square
series bounds the sums over blocks, uniformly in the shift.
-/

noncomputable section
open Finset
namespace Farhi

private theorem log_primes_le (s : Finset ℕ) (N : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ N) :
    (∑ p ∈ s, Real.log (p : ℝ)) ≤ N * Real.log 4 := by
  calc
    _ ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hP, hN⟩ := hs p hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hN), hP⟩
      · intro p hp _
        exact (log_pos (mem_filter.mp hp).2.two_le).le
    _ = Real.log (primorial N : ℝ) := by
      rw [primorial, Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2.pos.ne'
    _ ≤ Real.log ((4 : ℝ) ^ N) := by
      apply Real.log_le_log
      · exact_mod_cast primorial_pos N
      · exact_mod_cast primorial_le_four_pow N
    _ = _ := Real.log_pow 4 N

private def majorant (k : ℕ) :=
  (2 * Real.log 4 / (Real.log 2)^2) * (1 / (k : ℝ)^2)

private theorem majorant_summable : Summable majorant :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    (2 * Real.log 4 / (Real.log 2)^2)

private theorem majorant_nonneg (k : ℕ) : 0 ≤ majorant k := by
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold majorant
  positivity

private theorem block_le (s : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p = k) :
    (∑ p ∈ s, w 0 p) ≤ majorant k := by
  let D := (2 : ℝ)^k * (k * Real.log 2)^2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  calc
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) / D := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hP, hK⟩ := hs p hp
      have hpos := log_pos hP.two_le
      have hpk : (2 : ℝ)^k ≤ p := by
        rw [← hK]
        exact_mod_cast Nat.pow_log_le_self 2 hP.ne_zero
      have hl : k * Real.log 2 ≤ Real.log p := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpk
      calc
        _ = Real.log (p : ℝ) / (p * (Real.log p)^2) := by
          have hp' := hP.pos
          unfold w
          rw [add_zero]
          field_simp
        _ ≤ _ := by unfold D; gcongr
    _ = (∑ p ∈ s, Real.log (p : ℝ)) / D := by simp only [div_eq_mul_inv, sum_mul]
    _ ≤ ((↑(2 ^ (k+1) : ℕ) : ℝ) * Real.log 4) / D := by
      refine div_le_div_of_nonneg_right (log_primes_le s _ ?_) hD.le
      intro p hp
      obtain ⟨hP, hK⟩ := hs p hp
      rw [← hK]
      exact ⟨hP, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le⟩
    _ = majorant k := by
      unfold majorant D
      push_cast
      rw [pow_succ]
      field_simp

private theorem finite_primes_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, w 0 p) ≤ ∑' k, majorant k := by
  let t := s.image (Nat.log 2)
  have hmem : ∀ p ∈ s, Nat.log 2 p ∈ t := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hmem (w 0)]
  refine le_trans (sum_le_sum ?_) (majorant_summable.sum_le_tsum t fun k _ => majorant_nonneg k)
  intro k hk
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  have hpos : 0 < Nat.log 2 p := by
    have h := Nat.log_mono_right (b := 2) (hs p hp).two_le
    exact lt_of_lt_of_le (by decide : 0 < Nat.log 2 2) h
  apply block_le _ _ hpos
  intro q hq
  obtain ⟨hqs, hqk⟩ := mem_filter.mp hq
  exact ⟨hs q hqs, hqk⟩

/-- The prime series converges for every nonnegative shift. -/
theorem prime_summable {h : ℝ} (hh : 0 ≤ h) : Summable (fun p : primes => w h p.val) := by
  refine summable_of_sum_le (c := ∑' k, majorant k)
    (fun p => (w_pos hh (Nat.Prime.two_le p.property)).le) ?_
  intro s
  calc
    _ ≤ ∑ p ∈ s, w 0 p.val := by
      exact sum_le_sum fun p _ => w_anti le_rfl hh (Nat.Prime.two_le p.property)
    _ = ∑ p ∈ s.image Subtype.val, w 0 p := by
      rw [sum_image Subtype.val_injective.injOn]
    _ ≤ _ := by
      apply finite_primes_le
      intro p hp
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact q.property

/-- Uniform domination by the unshifted prime series gives continuity at zero too. -/
theorem prime_continuous : ContinuousOn piSum (Set.Ici 0) := by
  refine continuousOn_tsum (f := fun (p : primes) h => w h p.val) ?_ (prime_summable le_rfl) ?_
  · intro p
    unfold w
    refine continuousOn_const.div (continuousOn_const.mul
      (continuousOn_const.add continuousOn_id)) ?_
    intro h hh
    have hP : p.val.Prime := p.property
    have hl := log_pos hP.two_le
    have hp := hP.pos
    have hh' : 0 ≤ h := hh
    positivity
  · intro p h hh
    have hP : p.val.Prime := p.property
    rw [Real.norm_of_nonneg (w_pos hh hP.two_le).le]
    exact w_anti le_rfl hh hP.two_le

/-- The single term indexed by 2 witnesses strict decrease. -/
theorem prime_strict : StrictAntiOn piSum (Set.Ici 0) := by
  intro h hh u hu hlt
  exact Summable.tsum_lt_tsum (i := (⟨2, Nat.prime_two⟩ : primes))
    (fun p => w_anti hh hlt.le (Nat.Prime.two_le p.property))
    (w_strictAnti hh hlt Nat.prime_two.two_le) (prime_summable hu) (prime_summable hh)

theorem crossing (ha : 1 < piSum 0.78) (hb : piSum 0.90 < 1) :
    ∃ t, 0.78 < t ∧ t < 0.90 ∧ piSum t = 1 := by
  have hc : ContinuousOn piSum (Set.Icc 0.78 0.90) :=
    prime_continuous.mono (fun x hx => le_trans (by norm_num : (0 : ℝ) ≤ 0.78) hx.1)
  obtain ⟨t, ht, he⟩ :=
    intermediate_value_Ioo' (by norm_num : (0.78 : ℝ) ≤ 0.90) hc ⟨hb, ha⟩
  exact ⟨t, ht.1, ht.2, he⟩

theorem crossing_unique {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ht' : piSum t = 1) (hu' : piSum u = 1) : t = u :=
  prime_strict.injOn ht hu (ht'.trans hu'.symm)


/-- The terms indexed by 2 and 3 already exceed one. -/
theorem prime_zero_gt : 1 < piSum 0 := by
  have h2 : Real.log 2 < 7 / 10 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < (101 / 100)^70)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
  have h3 : Real.log 3 < 28 / 25 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5)
      (by norm_num : (3 : ℝ)^5 ≤ 2 ^ 8)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have h2' : 1 / (2 * (7 / 10)) ≤ w 0 2 := by
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold w
    rw [add_zero]
    push_cast
    gcongr
  have h3' : 1 / (3 * (28 / 25)) ≤ w 0 3 := by
    have hpos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    unfold w
    rw [add_zero]
    push_cast
    gcongr
  let p : primes := ⟨2, Nat.prime_two⟩
  let q : primes := ⟨3, Nat.prime_three⟩
  have hpq : p ≠ q := fun hp => (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val hp)
  have h := (prime_summable (le_refl 0)).sum_le_tsum {p, q}
    (fun r _ => (w_pos le_rfl (Nat.Prime.two_le r.property)).le)
  rw [sum_pair hpq] at h
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 / (2 * (7 / 10)) + 1 / (3 * (28 / 25)))
    ((add_le_add h2' h3').trans h)

open Filter Topology

/-- Arbitrarily large shifts make the prime sum arbitrarily small. -/
theorem prime_tendsto_zero : Tendsto piSum atTop (𝓝 0) := by
  have hdom : ∀ p : primes, ∀ h ∈ Set.Ici 0, ‖w h p.val‖ ≤ w 0 p.val := by
    intro p h hh
    have hP := Nat.Prime.two_le p.property
    rw [Real.norm_of_nonneg (w_pos hh hP).le]
    exact w_anti le_rfl hh hP
  have hlim : ∀ p : primes, Tendsto (fun h => w h p.val) atTop (𝓝 0) := by
    intro p
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast Nat.Prime.pos p.property
    have h : Tendsto (fun h : ℝ => (p.val : ℝ) * (Real.log p.val + h)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop hp
    simpa only [w, one_div] using tendsto_inv_atTop_zero.comp h
  have h := tendstoUniformlyOn_tsum (f := fun (p : primes) h => w h p.val)
    (prime_summable le_rfl) hdom
  have h' := h.tendstoUniformlyOnFilter.mono_right
    (le_principal_iff.mpr (Ici_mem_atTop 0))
  refine h'.tendsto_of_eventually_tendsto (L := fun _ => (0 : ℝ))
    (Eventually.of_forall fun s => ?_) tendsto_const_nhds
  simpa using tendsto_finset_sum s (fun p _ => hlim p)

/-- A unique positive crossing exists independently of any numerical enclosure. -/
theorem crossing_exists_unique : ∃! t, 0 < t ∧ piSum t = 1 := by
  obtain ⟨b, hb, h0b⟩ := ((prime_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hc : ContinuousOn piSum (Set.Icc 0 b) :=
    prime_continuous.mono (fun _ h => h.1)
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' h0b hc ⟨hb, prime_zero_gt⟩
  exact ⟨t, ⟨ht.1, he⟩, fun _ hu => crossing_unique hu.1.le ht.1.le hu.2 he⟩

end Farhi
end
end PartFarhiPrime

/-! ## FarhiRational -/
section PartFarhiRational
/-! Polynomial certificates for the shifted Laplace transforms in Appendix B.
The identities use exact arithmetic. Each sign follows from positivity of a
polynomial in the distance to the left endpoint of the interval. -/

noncomputable section
namespace Farhi.Transform

def B (s : ℝ) : ℝ :=
  1 / s - 3 / 10 / (s+1) - 7 / 10 / (s+2) + 3 / 10 / (s+3) - 3 / 10 / (s+4)
def C (s : ℝ) : ℝ :=
  1 / s - 3 / 2 / (s+2) + 1 / (s+3) - 1 / 2 / (s+4)
def A (s : ℝ) := s * (B s - B (s+1) / 2)
def G (s : ℝ) :=
  s * (C s - C (s+1) / 2) + C (s+1) / 20 - 11 * C (s+2) / 40
def P (s : ℝ) := s * (B s - B (s+2) / 4)

private def D (s : ℝ) := (s+1)*(s+2)*(s+3)*(s+4)*(s+5)
private def D6 (s : ℝ) := D s * (s+6)

private theorem D_pos {s : ℝ} (hs : 0 < s) : 0 < D s := by
  unfold D
  positivity

private theorem D6_pos {s : ℝ} (hs : 0 < s) : 0 < D6 s := by
  unfold D6 D
  positivity

set_option maxHeartbeats 1200000 in
private theorem mul_A {s : ℝ} (hs : 0 < s) :
    D s * A s =
      120 + 1611/10 * s + 737/10 * s^2 + 72/5 * s^3 + 1 * s^4 := by
  unfold A B D
  rw [show s+1+1 = s+2 by ring,
    show s+1+2 = s+3 by ring,
    show s+1+3 = s+4 by ring,
    show s+1+4 = s+5 by ring]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem mul_B {s : ℝ} (hs : 0 < s) :
    D s * B (s+1) =
      379/5 + 353/5 * s + 104/5 * s^2 + 2 * s^3 := by
  unfold B D
  rw [show s+1+1 = s+2 by ring,
    show s+1+2 = s+3 by ring,
    show s+1+3 = s+4 by ring,
    show s+1+4 = s+5 by ring]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem mul_P {s : ℝ} (hs : 0 < s) :
    D6 s * P s =
      720 + 12717/10 * s + 15623/20 * s^2 + 4431/20 * s^3 + 148/5 * s^4 + 3/2 * s^5 := by
  unfold P B D6 D
  rw [show s+2+1 = s+3 by ring,
    show s+2+2 = s+4 by ring,
    show s+2+3 = s+5 by ring,
    show s+2+4 = s+6 by ring]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
private theorem mul_G {s : ℝ} (hs : 0 < s) :
    D6 s * G s =
      13911/20 + 43387/40 * s + 2369/4 * s^2 + 6247/40 * s^3 + 401/20 * s^4 + 1 * s^5 := by
  unfold G C D6 D
  rw [show s+1+2 = s+3 by ring,
    show s+1+3 = s+4 by ring,
    show s+1+4 = s+5 by ring,
    show s+2+2 = s+4 by ring,
    show s+2+3 = s+5 by ring,
    show s+2+4 = s+6 by ring]
  field_simp
  ring

theorem A_pos {s : ℝ} (hs : 0 < s) : 0 < A s := by
  apply pos_of_mul_pos_right _ (D_pos hs).le
  rw [mul_A hs]
  positivity

theorem B_succ_pos {s : ℝ} (hs : 0 < s) : 0 < B (s+1) := by
  apply pos_of_mul_pos_right _ (D_pos hs).le
  rw [mul_B hs]
  positivity

set_option maxHeartbeats 1300000 in
private theorem even_one {s : ℝ} (hs : 2 ≤ s) :
    1 < (s-0.31*1+0.78) * (A s + 1 * B (s+1)/2) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-2 := sub_nonneg.mpr hs
  have hd := D_pos h
  have hc : 0 < (s-0.31*1+0.78) * (D s * A s + 1 * (D s * B (s+1))/2) - D s := by
    rw [mul_A h, mul_B h]
    unfold D
    have hpol : 0 < 14961/1000 + 30953/250 * (s-2) + 13967/200 * (s-2)^2 + 6649/500 * (s-2)^3 + 87/100 * (s-2)^4 := by positivity
    convert hpol using 1
    ring
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem even_end {s : ℝ} (hs : 2 ≤ s) :
    1 < (s-0.31*s+0.78) * (A s + s * B (s+1)/2) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-2 := sub_nonneg.mpr hs
  have hd := D_pos h
  have hc : 0 < (s-0.31*s+0.78) * (D s * A s + s * (D s * B (s+1))/2) - D s := by
    rw [mul_A h, mul_B h]
    unfold D
    have hpol : 0 < 4788/125 + 53973/250 * (s-2) + 86591/500 * (s-2)^2 + 5413/100 * (s-2)^3 + 934/125 * (s-2)^4 + 19/50 * (s-2)^5 := by positivity
    convert hpol using 1
    ring
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

theorem even {s r : ℝ} (hs : 2 ≤ s) (hr : 1 ≤ r) (hrs : r ≤ s) :
    1 / (s - 0.31*r + 0.78) < A s + r * B (s+1)/2 := by
  rw [div_lt_iff₀ (by linarith : 0 < s - 0.31*r + 0.78)]
  have hb := B_succ_pos (show 0 < s by linarith)
  have h₁ := mul_le_mul_of_nonneg_left (even_one hs).le (sub_nonneg.mpr hrs)
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hrs)) hb.le
  rcases hr.eq_or_lt with he | he
  · subst r
    rw [mul_comm]
    exact even_one hs
  have h₄ := mul_lt_mul_of_pos_left (even_end hs) (sub_pos.mpr he)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ s-1 by linarith)
  have h₅ := mul_nonneg (show 0 ≤ s-1 by linarith) h₃
  linarith only [h₁, h₅, h₄]

set_option maxHeartbeats 1300000 in
theorem possible_margin {s : ℝ} (hs : 1 ≤ s) :
    1.01 / (s+0.78) < P s := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-1 := sub_nonneg.mpr hs
  have hd := D6_pos h
  have hc : 0 < (s+0.78) * (D6 s * P s) - 1.01 * D6 s := by
    rw [mul_P h]
    unfold D6 D
    have hpol : 0 < 29499/100 + 1368919/1000 * (s-1) + 692931/500 * (s-1)^2 + 588561/1000 * (s-1)^3 + 61519/500 * (s-1)^4 + 25/2 * (s-1)^5 + 49/100 * (s-1)^6 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

theorem possible {s : ℝ} (hs : 1 ≤ s) :
    1 / (s+0.78) < P s := by
  have hd : 0 < s + 0.78 := by linarith
  exact lt_trans (div_lt_div_of_pos_right (by norm_num) hd) (possible_margin hs)

set_option maxHeartbeats 1300000 in
theorem forced {s : ℝ} (hs : 1 ≤ s) :
    G s < 1 / (s+0.90) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-1 := sub_nonneg.mpr hs
  have hd := D6_pos h
  have hc : 0 < D6 s - (s+0.90) * (D6 s * G s) := by
    rw [mul_G h]
    unfold D6 D
    have hpol : 0 < 19557/100 + 11479/100 * (s-1) + 7223/400 * (s-1)^2 + 93/16 * (s-1)^3 + 103/100 * (s-1)^4 + 1/20 * (s-1)^5 := by positivity
    convert hpol using 1
    ring
  rw [lt_div_iff₀ (by positivity : 0 < s + 0.90)]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_tail {s : ℝ} (hs : 10 ≤ s) :
    1 / (s+0.78) < A s := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-10 := sub_nonneg.mpr hs
  have hd := D_pos h
  have hc : 0 < (s+0.78) * (D s * A s) - D s := by
    rw [mul_A h]
    unfold D
    have hpol : 0 < 39039/50 + 271489/500 * (s-10) + 49773/500 * (s-10)^2 + 1783/250 * (s-10)^3 + 9/50 * (s-10)^4 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_2 {s : ℝ} (hs : 2 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*8) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-2 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*8))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 7466886/25 + 115750119/100 * (s-2) + 663492373/400 * (s-2)^2 + 317595039/250 * (s-2)^3 + 4772529059/8000 * (s-2)^4 + 292075383/1600 * (s-2)^5 + 1859429/50 * (s-2)^6 + 1250241/250 * (s-2)^7 + 6799137/16000 * (s-2)^8 + 65637/3200 * (s-2)^9 + 27/64 * (s-2)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_4 {s : ℝ} (hs : 4 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*21) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-4 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*21))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 189145728/25 + 15941376503/875 * (s-4) + 44168187832/2625 * (s-4)^2 + 118140970943/14000 * (s-4)^3 + 1760433799/672 * (s-4)^4 + 29860306123/56000 * (s-4)^5 + 24369515189/336000 * (s-4)^6 + 730387481/112000 * (s-4)^7 + 4144753/11200 * (s-4)^8 + 18999/1600 * (s-4)^9 + 9/56 * (s-4)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_6 {s : ℝ} (hs : 6 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*55) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-6 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*55))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 7739983944/125 + 70571658477/625 * (s-6) + 1077369494807/13750 * (s-6)^2 + 129529708587/4400 * (s-6)^3 + 1502932976327/220000 * (s-6)^4 + 456139372287/440000 * (s-6)^5 + 92144292197/880000 * (s-6)^6 + 48903309/7040 * (s-6)^7 + 11508501/40000 * (s-6)^8 + 581337/88000 * (s-6)^9 + 27/440 * (s-6)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

set_option maxHeartbeats 1300000 in
private theorem odd_8 {s : ℝ} (hs : 8 ≤ s) :
    1 / (s+0.78) < A s + 2 * A (3*s/2)/(3*149) := by
  have h : 0 < s := by linarith
  have hp : 0 ≤ s-8 := sub_nonneg.mpr hs
  have hd := D_pos h
  have h' : 0 < 3*s/2 := by positivity
  have hc : 0 < (s+0.78) * ((D s * A s) * D (3*s/2) + D s * (2 * (D (3*s/2) * A (3*s/2))/(3*149))) - D s * D (3*s/2) := by
    rw [mul_A h, mul_A h']
    unfold D
    have hpol : 0 < 1424639910096/3725 + 9725305546968/18625 * (s-8) + 20860255987963/74500 * (s-8)^2 + 24479612002173/298000 * (s-8)^3 + 8900319633329/596000 * (s-8)^4 + 2114467615893/1192000 * (s-8)^5 + 332896340969/2384000 * (s-8)^6 + 17052025611/2384000 * (s-8)^7 + 267672507/1192000 * (s-8)^8 + 178983/47680 * (s-8)^9 + 27/1192 * (s-8)^10 := by positivity
    convert hpol using 1
    ring
  rw [div_lt_iff₀ (by positivity : 0 < s + 0.78)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hd (D_pos h')).le
  linarith only [hc]

private theorem exp_lower {s : ℝ} {j : ℕ} {d : ℝ} (hs : s ≤ 2*j)
    (hd : (2.7182818286 : ℝ)^j ≤ d) : 1 / d ≤ Real.exp (-s/2) := by
  have h : Real.exp (s/2) ≤ d := calc
    _ ≤ Real.exp (j*1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 ^ j := Real.exp_nat_mul 1 j
    _ ≤ _ := (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le j).trans hd
  rw [neg_div, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) h

theorem odd {s : ℝ} (hs : 2 ≤ s) :
    1 / (s+0.78) < A s + 2 / 3 * Real.exp (-s/2) * A (3*s/2) := by
  have hs0 : 0 < s := by linarith
  have ha := A_pos (show 0 < 3*s/2 by positivity)
  by_cases h2 : s ≤ 4
  · have he := exp_lower (s := s) (j := 2) (d := 8) (by push_cast; linarith) (by norm_num)
    refine (odd_2 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  by_cases h4 : s ≤ 6
  · have he := exp_lower (s := s) (j := 3) (d := 21) (by push_cast; linarith) (by norm_num)
    refine (odd_4 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  by_cases h6 : s ≤ 8
  · have he := exp_lower (s := s) (j := 4) (d := 55) (by push_cast; linarith) (by norm_num)
    refine (odd_6 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  by_cases h8 : s ≤ 10
  · have he := exp_lower (s := s) (j := 5) (d := 149) (by push_cast; linarith) (by norm_num)
    refine (odd_8 (s := s) (by linarith)).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_right he ha.le]
  exact (odd_tail (by linarith : 10 ≤ s)).trans_le (le_add_of_nonneg_right (by positivity))

end Farhi.Transform
end
end PartFarhiRational

/-! ## FarhiEnvelopeDefs -/
section PartFarhiEnvelopeDefs
/-! Elementary comparison functions for the odd zeta series. -/

noncomputable section
namespace Farhi

def V (x : ℝ) : ℝ := 1 - x^2 - 0.3*x*(1+x)*(1-x)^2

def U (x : ℝ) : ℝ := 1 - x^2 - 0.5*x^2*(1-x)^2

def Ustar (t : ℝ) : ℝ :=
  (1 - (Real.exp (-t))^2) * (1 - 0.255 * Real.exp (-1.1*t) * (1 - Real.exp (-t)))

def Zplus (t : ℝ) : ℝ :=
  1 + Real.exp (-1.09*t) / 3 + Real.exp (-1.38*t) / (2*t)

def Zminus (t : ℝ) : ℝ :=
  1 + Real.exp (-1.10*t) / 3 + (1/(2*t) + 1/10) * Real.exp (-1.61*t)

end Farhi
end
end PartFarhiEnvelopeDefs

/-! ## FarhiLaplace -/
section PartFarhiLaplace
/-! Evaluate the Laplace transforms by linearity, retaining integrability. -/
noncomputable section
open MeasureTheory
namespace Farhi.Transform

structure Integral (f : ℝ → ℝ) (b : ℝ) : Prop where
  ok : IntegrableOn f (Set.Ioi 0)
  eq : (∫ t in Set.Ioi (0 : ℝ), f t) = b

namespace Integral
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (hf : Integral f a) (hg : Integral g b) :
    Integral (fun t => f t + g t) (a+b) := by
  refine ⟨hf.ok.add hg.ok, ?_⟩
  rw [integral_add hf.ok hg.ok, hf.eq, hg.eq]

theorem sub (hf : Integral f a) (hg : Integral g b) :
    Integral (fun t => f t - g t) (a-b) := by
  refine ⟨hf.ok.sub hg.ok, ?_⟩
  rw [integral_sub hf.ok hg.ok, hf.eq, hg.eq]

theorem scale (c : ℝ) (hf : Integral f a) :
    Integral (fun t => c * f t) (c*a) := by
  refine ⟨hf.ok.const_mul c, ?_⟩
  rw [integral_const_mul, hf.eq]

theorem congr (hf : Integral f a) (he : ∀ t, f t = g t) (he' : a = b) :
    Integral g b := by
  rw [← funext he, ← he']
  exact hf

theorem le (hf : Integral f a) (hg : Integral g b) (he : ∀ t, 0 < t → f t ≤ g t) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact setIntegral_mono_on hf.ok hg.ok measurableSet_Ioi he

end Integral

def decay (s t : ℝ) := Real.exp (-s*t)
def x (t : ℝ) := Real.exp (-t)

theorem decay_shift (s t : ℝ) (k : ℕ) :
    decay (s+k) t = decay s t * x t ^ k := by
  unfold decay x
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem decay_integral {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integral (fun t => decay s t * x t ^ k) (1/(s+k)) := by
  have h : -(s + (k : ℝ)) < 0 := by exact neg_neg_of_pos (by positivity)
  simp_rw [← decay_shift]
  refine ⟨integrableOn_exp_mul_Ioi h 0, ?_⟩
  unfold decay
  rw [integral_exp_mul_Ioi h 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

theorem V_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * V (x t)) (B s) := by
  have d := decay_integral hs
  have hw := ((((d 0).sub ((d 1).scale (3/10))).sub ((d 2).scale (7/10))).add
    ((d 3).scale (3/10))).sub ((d 4).scale (3/10))
  refine hw.congr (fun t => ?_) ?_
  · unfold V
    ring
  · unfold B
    push_cast
    ring

theorem U_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * U (x t)) (C s) := by
  have d := decay_integral hs
  have hw := (((d 0).sub ((d 2).scale (3/2))).add (d 3)).sub ((d 4).scale (1/2))
  refine hw.congr (fun t => ?_) ?_
  · unfold U
    ring
  · unfold C
    push_cast
    ring

theorem decay_one (s t : ℝ) : decay (s+1) t = decay s t * x t := by
  simpa using decay_shift s t 1

theorem decay_two (s t : ℝ) : decay (s+2) t = decay s t * x t ^ 2 := by
  simpa using decay_shift s t 2

def base (s t : ℝ) := decay s t * V (x t) * (1 - x t / 2) * s

theorem A_integral {s : ℝ} (hs : 0 < s) :
    Integral (base s) (A s) := by
  have h := V_integral (show 0 < s+1 by positivity)
  refine (((V_integral hs).sub (h.scale (1/2))).scale s).congr (fun t => ?_) ?_
  · unfold base
    rw [decay_one]
    ring
  · unfold A
    ring

theorem P_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * V (x t) * (1 - (x t)^2 / 4) * s) (P s) := by
  have h := V_integral (show 0 < s+2 by positivity)
  refine (((V_integral hs).sub (h.scale (1/4))).scale s).congr (fun t => ?_) ?_
  · rw [decay_two]
    ring
  · unfold P
    ring

theorem G_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * U (x t) * ((1 - x t / 2)*(s + 0.55*x t) - x t/2))
      (G s) := by
  have h := U_integral (show 0 < s+1 by positivity)
  have h' := U_integral (show 0 < s+2 by positivity)
  have h₀ := ((U_integral hs).sub (h.scale (1/2))).scale s
  refine ((h₀.add (h.scale (1/20))).sub (h'.scale (11/40))).congr (fun t => ?_) ?_
  · rw [decay_one, decay_two]
    ring
  · unfold G
    ring

theorem even_integral {s : ℝ} (hs : 0 < s) (r : ℝ) :
    Integral (fun t => decay s t * V (x t) * ((1 - x t / 2)*s + r*x t/2))
      (A s + r * B (s+1)/2) := by
  have h := V_integral (show 0 < s+1 by positivity)
  refine ((A_integral hs).add (h.scale (r/2))).congr (fun t => ?_) ?_
  · unfold base
    rw [decay_one]
    ring
  · ring

theorem odd_integral {s : ℝ} (hs : 0 < s) :
    Integral (fun t => decay s t * V (x t) * (1 - x t / 2) *
        (s + s * Real.exp (-(1+t)*(s/2))))
      (A s + 2/3 * Real.exp (-s/2) * A (3*s/2)) := by
  have h := A_integral (show 0 < 3*s/2 by positivity)
  refine ((A_integral hs).add (h.scale (2/3 * Real.exp (-s/2)))).congr (fun t => ?_) rfl
  have he : Real.exp (-s/2) * decay (3*s/2) t = decay s t * Real.exp (-(1+t)*(s/2)) := by
    unfold decay
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold base
  linear_combination (s * V (x t) * (1 - x t / 2)) * he

end Farhi.Transform
end
end PartFarhiLaplace

/-! ## FarhiCrossSeries -/
section PartFarhiCrossSeries
/-!
# Two Laplace transforms for the prime crossing

The prime sum and an elementary logarithm both have positive expansions.
Their integrals can be computed term by term, including the endpoint at zero.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Cross
open Transform

theorem integral_series {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ} {a : ι → ℝ}
    {g : ℝ → ℝ} {b : ℝ} (hf : ∀ i, Integral (f i) (a i))
    (hp : ∀ i t, 0 ≤ f i t) (hs : HasSum a b) (hb : 0 < b)
    (he : ∀ t, 0 < t → (∑' i, f i t) = g t) : Integral g b := by
  have ha (i : ι) : (∫ t in Set.Ioi (0 : ℝ), ‖f i t‖) = a i := by
    simp only [Real.norm_of_nonneg (hp i _), (hf i).eq]
  have hsum : Summable fun i => ∫ t in Set.Ioi (0 : ℝ), ‖f i t‖ :=
    hs.summable.congr fun i => (ha i).symm
  have hi := hasSum_integral_of_summable_integral_norm (F := f) (fun i => (hf i).ok) hsum
  have heq : (∫ t in Set.Ioi (0 : ℝ), g t) = b := by
    rw [← integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono he)]
    have heq' : (fun i => ∫ t in Set.Ioi (0 : ℝ), f i t) = a := funext fun i => (hf i).eq
    rw [heq'] at hi
    exact hi.unique hs
  refine ⟨?_, heq⟩
  by_contra hn
  exact hb.ne' (heq.symm.trans (integral_undef hn))

theorem basic_int {s : ℝ} (hs : 0 < s) : Integral (decay s) (1 / s) := by
  simpa using (decay_integral hs 0)

def q (p : ℕ) (t : ℝ) := (p : ℝ) ^ (-(1+t))

theorem q_eq {p : ℕ} (hp : p.Prime) (t : ℝ) :
    q p t = (1 / (p : ℝ)) * decay (Real.log p) t := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [q, show -(1+t) = -t - 1 by ring, Real.rpow_sub_one h.ne',
    Real.rpow_def_of_pos h, decay, neg_mul, mul_neg]
  ring

theorem decay_add (a b t : ℝ) : decay (a+b) t = decay a t * decay b t := by
  rw [decay, decay, decay, ← Real.exp_add]
  congr 1
  ring

def primeSeries (t : ℝ) := ∑' p : primes, q p.val t

theorem prime_int {h : ℝ} (hh : 0 ≤ h) :
    Integral (fun t => decay h t * primeSeries t) (piSum h) := by
  have hp : 0 < piSum h :=
    (w_pos hh Nat.prime_two.two_le).trans_le
      ((prime_summable hh).le_tsum (⟨2, Nat.prime_two⟩ : primes)
        (fun p _ => (w_pos hh (Nat.Prime.two_le p.property)).le))
  refine integral_series (f := fun (p : primes) t => decay h t * q p.val t)
    ?_ ?_ (prime_summable hh).hasSum hp ?_
  · intro p
    have hp : p.val.Prime := p.property
    have hpos := add_pos_of_pos_of_nonneg (log_pos hp.two_le) hh
    refine ((basic_int hpos).scale (1 / (p.val : ℝ))).congr (fun t => ?_) ?_
    · dsimp only
      rw [q_eq hp, decay_add]
      ring
    · simp only [w, div_eq_mul_inv, mul_inv_rev]
      ring
  · intro p t
    unfold decay q
    positivity
  · intro t _
    exact tsum_mul_left

def jTerm (h : ℝ) (k : ℕ) := 1 / (((k : ℝ)+1) * (h + 2*(k+1)))
def J (h : ℝ) := ∑' k, jTerm h k

theorem jTerm_sum {h : ℝ} (hh : 0 ≤ h) : Summable (jTerm h) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun n => by unfold jTerm; positivity) ?_ hs
  intro k
  simp only [Function.comp_apply, Nat.cast_succ, jTerm]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [show 0 ≤ (k : ℝ) by positivity]

theorem J_pos {h : ℝ} (hh : 0 ≤ h) : 0 < J h := by
  refine lt_of_lt_of_le ?_ ((jTerm_sum hh).le_tsum 0 fun n _ => ?_) <;>
    unfold jTerm <;> positivity

theorem x_pos (t : ℝ) : 0 < x t := Real.exp_pos _

theorem x_lt {t : ℝ} (ht : 0 < t) : x t < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)

theorem log_sum {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun k : ℕ => q^(k+1) / ((k : ℝ)+1)) (-Real.log (1-q)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg h0).trans_lt h1)

theorem J_int {h : ℝ} (hh : 0 ≤ h) :
    Integral (fun t => decay h t * -Real.log (1 - x t ^ 2)) (J h) := by
  refine integral_series (f := fun (k : ℕ) t => decay h t * ((x t ^ 2)^(k+1) / ((k : ℝ)+1)))
    ?_ ?_ (jTerm_sum hh).hasSum (J_pos hh) ?_
  · intro k
    have hk : 0 < h + 2*((k : ℝ)+1) := by positivity
    refine ((basic_int hk).scale (1 / ((k : ℝ)+1))).congr (fun t => ?_) ?_
    · rw [show h + 2*((k : ℝ)+1) = h + ((2 * (k+1) : ℕ) : ℝ) by push_cast; ring,
        decay_shift, pow_mul]
      ring
    · simp only [jTerm, div_eq_mul_inv, mul_inv_rev]
      ring
  · intro k t
    unfold decay x
    positivity
  · intro t ht
    have hq : x t ^ 2 < 1 := pow_lt_one₀ (x_pos t).le (x_lt ht) (by decide)
    exact ((log_sum (sq_nonneg _) hq).mul_left (decay h t)).tsum_eq

end Farhi.Cross
end
end PartFarhiCrossSeries

/-! ## FarhiCrossJ -/
section PartFarhiCrossJ
/-!
# Rational bounds for the logarithmic series

After the first eight terms, compare the summands with successive
differences of `1 / (2 * (n + c))`, taking a different shift on each side.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross

private def tail (c : ℝ) (n : ℕ) := 1 / (2 * ((n : ℝ)+c))

private theorem tail_lim (c : ℝ) : Tendsto (tail c) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + c)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  unfold tail
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h

private def approx (h c : ℝ) (n : ℕ) := (∑ i ∈ range n, jTerm h i) + tail c n

private theorem approx_lim {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    Tendsto (fun n : ℕ => approx h c (n+8)) atTop (𝓝 (J h)) := by
  have hlim := ((jTerm_sum hh).hasSum.tendsto_sum_nat.add (tail_lim c)).comp
    (tendsto_add_atTop_nat 8)
  simpa only [Function.comp_def, J, approx, add_zero] using hlim

private theorem left_step {n : ℕ} (hn : 8 ≤ n) :
    tail 0.71 n - tail 0.71 (n+1) ≤ jTerm 0.78 n := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  unfold tail jTerm
  push_cast
  field_simp
  nlinarith

private theorem right_step {n : ℕ} (hn : 8 ≤ n) :
    jTerm 0.90 n ≤ tail 0 n - tail 0 (n+1) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold tail jTerm
  push_cast
  field_simp
  nlinarith

theorem J_lower : 0.64806 ≤ J 0.78 := by
  suffices h : ∀ n : ℕ, 0.64806 ≤ approx 0.78 0.71 (n+8) from
    ge_of_tendsto (approx_lim (by norm_num : (0 : ℝ) ≤ 0.78) 0.71) (Eventually.of_forall h)
  intro n
  induction n with
  | zero => norm_num [approx, jTerm, tail, sum_range_succ]
  | succ n ih =>
    rw [Nat.succ_add, approx, sum_range_succ]
    unfold approx at ih
    linarith only [ih, left_step (n := n+8) (by omega)]

theorem J_upper : J 0.90 ≤ 0.6341 := by
  suffices h : ∀ n : ℕ, approx 0.90 0 (n+8) ≤ 0.6341 from
    le_of_tendsto (approx_lim (by norm_num : (0 : ℝ) ≤ 0.90) 0) (Eventually.of_forall h)
  intro n
  induction n with
  | zero => norm_num [approx, jTerm, tail, sum_range_succ]
  | succ n ih =>
    rw [Nat.succ_add, approx, sum_range_succ]
    unfold approx at ih
    linarith only [ih, right_step (n := n+8) (by omega)]

end Farhi.Cross
end
end PartFarhiCrossJ

/-! ## FarhiEdge -/
section PartFarhiEdge
noncomputable section
open Finset
namespace Farhi

def incoming (e : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 2 n, e m n

structure Flow (e : ℕ → ℕ → ℝ) (r : ℕ → ℝ) : Prop where
  nonneg : ∀ m n, 0 ≤ e m n
  support : ∀ m n, e m n ≠ 0 → 2 ≤ m ∧ m ∣ n ∧ m < n
  prime : ∀ p : ℕ, p.Prime → ∀ S : Finset ℕ, ∑ n ∈ S, e p n ≤ r p
  comp : ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → ∀ S : Finset ℕ, ∑ n ∈ S, e m n ≤ incoming e m

end Farhi
end
end PartFarhiEdge

/-! ## FarhiKernel -/
section PartFarhiKernel
/-!
# The finite product and the pointwise flux identity

The exponent of the factor 2 grows at rate 1. Each other prime has
rate equal to its natural logarithm. For a finite set of primes `D`,
the product of the factors `1 - q p t` normalizes the vertex masses.

At a vertex whose prime divisors all belong to `D`, direct
differentiation gives the outgoing densities minus the incoming ones.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Kernel

def rate (p : ℕ) : ℝ := if p = 2 then 1 else Real.log p

def q (p : ℕ) (t : ℝ) : ℝ := Real.exp (-rate p * t) / (p : ℝ)

/-- The decay exponent of a vertex. -/
def score (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * rate p

def normFactor (D : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ D, (1 - q p t)

/-- The mass, for a given normalizing function `z`. -/
def mass (z : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  z t * (Real.exp (-score n * t) / (n : ℝ))

/-- Instantaneous flux from `n` to `n * p`. -/
def density (z : ℝ → ℝ) (n p : ℕ) (t : ℝ) : ℝ :=
  mass z n t * (((n.factorization p : ℝ) + 1) * rate p * q p t / (1 - q p t))

/-- Integrated flux from `n` to `n * p`. -/
def cost (z : ℝ → ℝ) (n p : ℕ) : ℝ :=
  ∫ t in Set.Ioi 0, density z n p t

variable {n p : ℕ} {D : Finset ℕ} {t : ℝ}

theorem rate_pos (hp : p.Prime) : 0 < rate p := by
  unfold rate
  split
  · exact one_pos
  exact log_pos hp.two_le

theorem q_pos (hp : p.Prime) (t : ℝ) : 0 < q p t :=
  div_pos (Real.exp_pos _) (by exact_mod_cast hp.pos)

theorem q_half (hp : p.Prime) (ht : 0 ≤ t) : q p t ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hex : Real.exp (-rate p * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_pos hp).le) ht)
  unfold q
  gcongr

theorem one_sub_q_pos (hp : p.Prime) (ht : 0 ≤ t) : 0 < 1 - q p t := by
  linarith [q_half hp ht]

theorem score_on (hD : n.primeFactors ⊆ D) :
    score n = ∑ p ∈ D, (n.factorization p : ℝ) * rate p := by
  apply sum_subset hD
  intro p _ hp
  have he : n.factorization p = 0 := by
    simpa [← Nat.support_factorization] using hp
  simp [he]

theorem score_add {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    score (m * n) = score m + score n := by
  have he := Nat.primeFactors_mul hm hn
  unfold score at *
  rw [he]
  rw [show (∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * rate p) =
    ∑ p ∈ m.primeFactors ∪ n.primeFactors, (m.factorization p : ℝ) * rate p from
      score_on subset_union_left]
  rw [show (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * rate p) =
    ∑ p ∈ m.primeFactors ∪ n.primeFactors, (n.factorization p : ℝ) * rate p from
      score_on subset_union_right]
  simp [Nat.factorization_mul hm hn, add_mul, sum_add_distrib]

@[simp] theorem score_one : score 1 = 0 := by simp [score]

theorem score_prime (hp : p.Prime) : score p = rate p := by
  simp [score, hp.primeFactors, hp.factorization_self]

theorem score_pos (hn : 1 < n) : 0 < score n := by
  apply sum_pos _ (Nat.nonempty_primeFactors.mpr hn)
  intro p hp
  obtain ⟨h, hpn, hn'⟩ := Nat.mem_primeFactors.mp hp
  exact mul_pos (by exact_mod_cast h.factorization_pos_of_dvd hn' hpn) (rate_pos h)

theorem score_nonneg (n : ℕ) : 0 ≤ score n := by
  apply sum_nonneg
  intro p hp
  exact mul_nonneg (by positivity) (rate_pos (Nat.mem_primeFactors.mp hp).1).le

theorem normFactor_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (ht : 0 ≤ t) :
    0 ≤ normFactor D t :=
  prod_nonneg fun p hp => (one_sub_q_pos (hD p hp) ht).le

theorem normFactor_le_one (hD : ∀ p ∈ D, Nat.Prime p) (ht : 0 ≤ t) :
    normFactor D t ≤ 1 :=
  prod_le_one (fun p hp => (one_sub_q_pos (hD p hp) ht).le)
    (fun p hp => sub_le_self _ (q_pos (hD p hp) _).le)

theorem mass_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ mass (normFactor D) n t :=
  mul_nonneg (normFactor_nonneg hD ht) (by positivity)

theorem mass_le_one (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (ht : 0 ≤ t) :
    mass (normFactor D) n t ≤ 1 := by
  have hex : Real.exp (-score n * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (score_nonneg n)) ht)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_one₀ (normFactor_le_one hD ht) (by positivity)
    ((div_le_one (by positivity : 0 < (n : ℝ))).mpr (hex.trans h1))

theorem mass_mul (z : ℝ → ℝ) (hn : 0 < n) (hp : p.Prime) (t : ℝ) :
    mass z (n * p) t = mass z n t * q p t := by
  unfold mass q
  rw [score_add hn.ne' hp.ne_zero, score_prime hp, neg_add, add_mul, Real.exp_add, Nat.cast_mul]
  ring

theorem q_deriv (p : ℕ) (t : ℝ) :
    HasDerivAt (q p) (-rate p * q p t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-rate p)).exp).div_const (p : ℝ)
  convert h using 1
  unfold q
  ring

theorem normFactor_deriv (hD : ∀ p ∈ D, Nat.Prime p) (ht : 0 ≤ t) :
    HasDerivAt (normFactor D)
      (normFactor D t * ∑ p ∈ D, rate p * q p t / (1 - q p t)) t := by
  induction D using Finset.induction_on with
  | empty => simpa [normFactor] using hasDerivAt_const t (1 : ℝ)
  | @insert p D hpd ih =>
    have hp := hD p (mem_insert_self _ _)
    have hd := ih (fun r hr => hD r (mem_insert_of_mem hr))
    have hne := (one_sub_q_pos hp ht).ne'
    have his : normFactor (insert p D) = fun x => (1 - q p x) * normFactor D x := by
      funext x
      simp [normFactor, hpd]
    rw [his, sum_insert hpd]
    convert ((q_deriv p t).const_sub 1).mul hd using 1
    field_simp

theorem mass_deriv (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (ht : 0 ≤ t) :
    HasDerivAt (mass (normFactor D) n)
      (mass (normFactor D) n t *
        ((∑ p ∈ D, rate p * q p t / (1 - q p t)) - score n)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-score n)).exp).div_const (n : ℝ)
  convert (normFactor_deriv hD ht).mul h using 1
  unfold mass
  ring

theorem unit_balance (z : ℝ → ℝ) (hn : 0 < n) (hp : p.Prime) (ht : 0 ≤ t) :
    density z n p t - (if p ∈ n.primeFactors then density z (n / p) p t else 0) =
      mass z n t * (rate p * q p t / (1 - q p t) - (n.factorization p : ℝ) * rate p) := by
  have hne := (one_sub_q_pos hp ht).ne'
  by_cases h : p ∈ n.primeFactors
  · rw [if_pos h]
    have hd := (Nat.mem_primeFactors.mp h).2.1
    have he := Nat.div_mul_cancel hd
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hm' : mass z n t = mass z (n / p) t * q p t := by
      simpa only [he] using mass_mul z hm hp t
    have hv : n.factorization p = (n / p).factorization p + 1 := by
      calc
        _ = ((n / p) * p).factorization p := by rw [he]
        _ = _ := by simp [Nat.factorization_mul hm.ne' hp.ne_zero, hp.factorization_self]
    unfold density
    rw [hm', hv, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [if_neg h]
  have hnd : ¬p ∣ n := fun hd => h (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
  simp [density, Nat.factorization_eq_zero_of_not_dvd hnd]

/-- Finite conservation law. -/
theorem balance (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hs : n.primeFactors ⊆ D)
    (ht : 0 ≤ t) :
    HasDerivAt (mass (normFactor D) n)
      ((∑ p ∈ D, density (normFactor D) n p t) -
        ∑ p ∈ n.primeFactors, density (normFactor D) (n / p) p t) t := by
  convert mass_deriv hD n ht using 1
  rw [score_on hs, ← sum_sub_distrib, mul_sum]
  have hfilter : (D.filter (fun p => p ∈ n.primeFactors)) = n.primeFactors := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  have he : (∑ p ∈ n.primeFactors, density (normFactor D) (n / p) p t) =
      ∑ p ∈ D, if p ∈ n.primeFactors then density (normFactor D) (n / p) p t else 0 := by
    rw [← sum_filter, hfilter]
  rw [he, ← sum_sub_distrib]
  exact sum_congr rfl fun p hp => unit_balance _ hn (hD p hp) ht

/-- Finite prime sets used to exhaust the Euler product. -/
def dirs (N : ℕ) : Finset ℕ := (Icc 2 N).filter Nat.Prime

theorem dirs_prime (N : ℕ) : ∀ p ∈ dirs N, Nat.Prime p :=
  fun _ hp => (mem_filter.mp hp).2

theorem mem_dirs {N : ℕ} : p ∈ dirs N ↔ p.Prime ∧ p ≤ N := by
  simp only [dirs, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.two_le, h.2⟩, h.1⟩⟩

/-- The limiting normalizer. This includes the factor at 2, so it equals
`(1 - q 2 t)` divided by the odd zeta sum when `t > 0`. -/
def Z (t : ℝ) : ℝ := ⨅ N : ℕ, normFactor (dirs N) t

/-- The edge weight indexed by source and destination. -/
def E (m n : ℕ) : ℝ :=
  if 2 ≤ m ∧ m ∣ n ∧ (n / m).Prime then cost Z m (n / m) else 0

/-- The budget arriving at a prime from the root. -/
def r (p : ℕ) : ℝ := cost Z 1 p

theorem E_mul {m : ℕ} (hm : 2 ≤ m) (hp : p.Prime) :
    E m (m * p) = cost Z m p := by
  have hm' : 0 < m := by omega
  simp [E, hm, Nat.mul_div_cancel_left _ hm', hp]

theorem cofactor {m : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    0 < n / m ∧ n / m ∣ n ∧ n / (n / m) = m := by
  have hm := Nat.pos_of_dvd_of_pos hd hn
  have hx := Nat.div_pos (Nat.le_of_dvd hn hd) hm
  have he := Nat.div_mul_cancel hd
  exact ⟨hx, ⟨m, he.symm⟩, by simpa only [he] using Nat.mul_div_cancel_left m hx⟩

theorem incoming_eq (hn : 2 ≤ n) (hc : ¬n.Prime) :
    incoming E n = ∑ p ∈ n.primeFactors, cost Z (n / p) p := by
  have hn' : 0 < n := by omega
  unfold incoming E
  rw [← sum_filter]
  symm
  apply sum_bij (fun p _ => n / p)
  · intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hpos, hd', he⟩ := cofactor hn' hd
    have h2 : 2 ≤ n / p := by
      by_contra h
      have h1 : n / p = 1 := by omega
      rw [h1, Nat.div_one] at he
      exact hc (he.symm ▸ hpr)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, Nat.div_le_self _ _⟩, h2, hd', by rwa [he]⟩
  · intro p hp q hq h
    have he := (cofactor hn' (Nat.mem_primeFactors.mp hp).2.1).2.2
    rw [h, (cofactor hn' (Nat.mem_primeFactors.mp hq).2.1).2.2] at he
    exact he.symm
  · intro m hm
    obtain ⟨_, _, hd, hp⟩ := mem_filter.mp hm
    obtain ⟨_, hd', he⟩ := cofactor hn' hd
    exact ⟨n / m, Nat.mem_primeFactors.mpr ⟨hp, hd', hn'.ne'⟩, he⟩
  · intro p hp
    rw [(cofactor hn' (Nat.mem_primeFactors.mp hp).2.1).2.2]

end Farhi.Kernel
end
end PartFarhiKernel

/-! ## FarhiFlowCalculus -/
section PartFarhiFlowCalculus
/-!
# From flux densities to a conservation inequality

Integrate the finite identity on the positive half-line. At infinity
the unit vertex has mass one and every other vertex has mass zero.
At the other endpoint the mass is nonnegative, giving the correct
inequality. Dominated convergence applies separately to each edge.
-/

noncomputable section
open Finset Filter Topology MeasureTheory
namespace Farhi.Kernel

variable {n p : ℕ} {D : Finset ℕ} {t : ℝ}

theorem tends_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

theorem normFactor_tendsto (hD : ∀ p ∈ D, Nat.Prime p) :
    Tendsto (normFactor D) atTop (𝓝 1) := by
  have h : ∀ p ∈ D, Tendsto (fun x => 1 - q p x) atTop (𝓝 1) := by
    intro p hp
    simpa [q] using ((tends_zero (rate_pos (hD p hp))).div_const (p : ℝ)).const_sub 1
  simpa [normFactor] using
    (tendsto_finset_prod (f := fun p x => 1 - q p x) (a := fun _ => 1) D h)

theorem mass_tendsto (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) :
    Tendsto (mass (normFactor D) n) atTop (𝓝 (if n = 1 then 1 else 0)) := by
  unfold mass
  by_cases he : n = 1
  · subst n
    simpa using normFactor_tendsto hD
  have hs := score_pos (show 1 < n by omega)
  simpa [he] using (normFactor_tendsto hD).mul ((tends_zero hs).div_const (n : ℝ))

/-- An integrable upper envelope independent of the prime cutoff. -/
def bound (n p : ℕ) (t : ℝ) : ℝ :=
  (((n.factorization p : ℝ) + 1) * rate p * q p t) * 2

theorem bound_integrable (n : ℕ) (hp : p.Prime) :
    IntegrableOn (bound n p) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos hp)) 0
  exact (((h.div_const (p : ℝ)).const_mul (((n.factorization p : ℝ) + 1) * rate p)).mul_const 2)

theorem finite_density_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (hp : p.Prime)
    (ht : 0 ≤ t) : 0 ≤ density (normFactor D) n p t := by
  have hq := q_pos hp t
  have hd := one_sub_q_pos hp ht
  have ha := rate_pos hp
  exact mul_nonneg (mass_nonneg hD _ ht) (by positivity)

theorem finite_density_bound (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hp : p.Prime)
    (ht : 0 ≤ t) : ‖density (normFactor D) n p t‖ ≤ bound n p t := by
  rw [Real.norm_of_nonneg (finite_density_nonneg hD n hp ht)]
  have hq := q_pos hp t
  have hd := one_sub_q_pos hp ht
  have ha := rate_pos hp
  have hnum : 0 ≤ ((n.factorization p : ℝ) + 1) * rate p * q p t := by positivity
  unfold density bound
  refine (mul_le_of_le_one_left (by positivity) (mass_le_one hD hn ht)).trans ?_
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg hnum (sub_nonneg.mpr (q_half hp ht))]

theorem finite_density_measurable (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (hp : p.Prime) :
    AEStronglyMeasurable (density (normFactor D) n p)
      (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  have ht' := (Set.mem_Ioi.mp ht).le
  have hm := (mass_deriv hD n ht').continuousAt
  have hq := (q_deriv p t).continuousAt
  have hd := (one_sub_q_pos hp ht').ne'
  apply ContinuousAt.continuousWithinAt
  exact hm.mul (((continuousAt_const.mul hq).div (continuousAt_const.sub hq) hd))

theorem finite_density_integrable (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n)
    (hp : p.Prime) : IntegrableOn (density (normFactor D) n p) (Set.Ioi 0) := by
  refine (bound_integrable n hp).mono' (finite_density_measurable hD n hp) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact finite_density_bound hD hn hp (Set.mem_Ioi.mp ht).le

theorem finite_cost_nonneg (hD : ∀ p ∈ D, Nat.Prime p) (n : ℕ) (hp : p.Prime) :
    0 ≤ cost (normFactor D) n p := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact finite_density_nonneg hD _ hp (Set.mem_Ioi.mp ht).le

theorem finite_balance (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hs : n.primeFactors ⊆ D) :
    (∑ p ∈ D, cost (normFactor D) n p) -
      (∑ p ∈ n.primeFactors, cost (normFactor D) (n / p) p) =
      (if n = 1 then 1 else 0) - mass (normFactor D) n 0 := by
  have ho : ∀ p ∈ D, IntegrableOn (density (normFactor D) n p) (Set.Ioi 0) :=
    fun p hp => finite_density_integrable hD hn (hD p hp)
  have hi : ∀ p ∈ n.primeFactors,
      IntegrableOn (density (normFactor D) (n / p) p) (Set.Ioi 0) := by
    intro p hp
    exact finite_density_integrable hD (cofactor hn (Nat.mem_primeFactors.mp hp).2.1).1
      (hD p (hs hp))
  have hout := integrable_finset_sum D ho
  have hin := integrable_finset_sum n.primeFactors hi
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f' := fun t => (∑ p ∈ D, density (normFactor D) n p t) -
      ∑ p ∈ n.primeFactors, density (normFactor D) (n / p) p t)
    (fun _ ht => balance hD hn hs (Set.mem_Ici.mp ht))
    (hout.sub hin) (mass_tendsto hD hn)
  rw [integral_sub hout hin, integral_finset_sum D ho, integral_finset_sum _ hi] at he
  exact he

/-- Only finitely many outgoing edges are retained. -/
theorem finite_bound (hD : ∀ p ∈ D, Nat.Prime p) (hn : 0 < n) (hs : n.primeFactors ⊆ D)
    {S : Finset ℕ} (hS : S ⊆ D) :
    ∑ p ∈ S, cost (normFactor D) n p ≤
      (if n = 1 then 1 else 0) + ∑ p ∈ n.primeFactors, cost (normFactor D) (n / p) p := by
  have h := sum_le_sum_of_subset_of_nonneg hS
    (fun p hp _ => finite_cost_nonneg hD n (hD p hp))
  linarith [finite_balance hD hn hs, mass_nonneg hD n (le_refl 0)]

theorem normFactor_limit (ht : 0 ≤ t) :
    Tendsto (fun N => normFactor (dirs N) t) atTop (𝓝 (Z t)) := by
  apply tendsto_atTop_ciInf
  · intro N M hNM
    have hsub : dirs N ⊆ dirs M := by
      intro p hp
      obtain ⟨hp', hN⟩ := mem_dirs.mp hp
      exact mem_dirs.mpr ⟨hp', hN.trans hNM⟩
    apply prod_le_prod_of_subset_of_le_one hsub
    · exact fun p hp => (one_sub_q_pos (dirs_prime M p hp) ht).le
    exact fun p hp _ => sub_le_self _ (q_pos (dirs_prime M p hp) _).le
  · refine ⟨0, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact normFactor_nonneg (dirs_prime N) ht

theorem Z_nonneg (ht : 0 ≤ t) : 0 ≤ Z t :=
  ge_of_tendsto (normFactor_limit ht) (Eventually.of_forall fun N =>
    normFactor_nonneg (dirs_prime N) ht)

theorem Z_le_one (ht : 0 ≤ t) : Z t ≤ 1 :=
  le_of_tendsto (normFactor_limit ht) (Eventually.of_forall fun N =>
    normFactor_le_one (dirs_prime N) ht)

theorem density_limit (n p : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun N => density (normFactor (dirs N)) n p t) atTop (𝓝 (density Z n p t)) :=
  ((normFactor_limit ht).mul_const _).mul_const _

theorem density_limit_ae (n p : ℕ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun N => density (normFactor (dirs N)) n p t) atTop (𝓝 (density Z n p t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact density_limit n p (Set.mem_Ioi.mp ht).le

theorem density_integrable (hn : 0 < n) (hp : p.Prime) :
    IntegrableOn (density Z n p) (Set.Ioi 0) := by
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => finite_density_measurable (dirs_prime N) n hp) (density_limit_ae n p)
  refine (bound_integrable n hp).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := (Set.mem_Ioi.mp ht).le
  exact le_of_tendsto (density_limit n p ht').norm (Eventually.of_forall fun N =>
    finite_density_bound (dirs_prime N) hn hp ht')

theorem cost_limit (hn : 0 < n) (hp : p.Prime) :
    Tendsto (fun N => cost (normFactor (dirs N)) n p) atTop (𝓝 (cost Z n p)) := by
  refine tendsto_integral_of_dominated_convergence (bound n p)
    (fun N => finite_density_measurable (dirs_prime N) n hp) (bound_integrable n hp)
    ?_ (density_limit_ae n p)
  intro N
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact finite_density_bound (dirs_prime N) hn hp (Set.mem_Ioi.mp ht).le

theorem cost_nonneg (hn : 0 < n) (hp : p.Prime) : 0 ≤ cost Z n p :=
  ge_of_tendsto (cost_limit hn hp) (Eventually.of_forall fun N =>
    finite_cost_nonneg (dirs_prime N) n hp)

end Farhi.Kernel
end
end PartFarhiFlowCalculus

/-! ## FarhiOddEuler -/
section PartFarhiOddEuler
/-!
# Euler product for the odd zeta factor

Split the ordinary Dirichlet series into its even and odd parts, and
remove the Euler factor at two. The remaining product identifies the
normalization in the integral kernel.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi

def oddTerm (t : ℝ) (k : ℕ) : ℝ := 1 / ((2 * (k : ℝ) + 1) ^ (1 + t))

def oddZ (t : ℝ) : ℝ := ∑' k : ℕ, oddTerm t k

variable {t : ℝ}

private def plainChar (ht : 0 < t) : ℕ →*₀ ℝ where
  toFun := fun n => (n : ℝ) ^ (-(1 + t))
  map_zero' := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1+t) ≠ 0)]
  map_one' := by simp
  map_mul' := by
    intro m n
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

private theorem plain_summable (ht : 0 < t) : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + t))) :=
  Real.summable_nat_rpow.mpr (by linarith)

private theorem plain_product (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(1 + t)))⁻¹)
      atTop (𝓝 (∑' n : ℕ, (n : ℝ) ^ (-(1 + t)))) := by
  apply EulerProduct.eulerProduct_completely_multiplicative (f := plainChar ht)
  apply (plain_summable ht).congr
  intro n
  exact (Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-(1 + t)))).symm

theorem oddTerm_eq (t : ℝ) (k : ℕ) :
    oddTerm t k = ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + t)) := by
  rw [Real.rpow_neg (by positivity)]
  simp [oddTerm, one_div]

theorem oddTerm_summable (ht : 0 < t) : Summable (oddTerm t) := by
  have h : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro k l h
    dsimp only at h
    omega
  exact ((plain_summable ht).comp_injective h).congr (fun k => (oddTerm_eq t k).symm)

theorem oddZ_ge_one (ht : 0 < t) : 1 ≤ oddZ t := by
  have h := (oddTerm_summable ht).le_tsum 0 (fun k _ => by unfold oddTerm; positivity)
  simpa [oddTerm, oddZ] using h

theorem oddZ_pos (ht : 0 < t) : 0 < oddZ t := zero_lt_one.trans_le (oddZ_ge_one ht)

private theorem oddZ_split (ht : 0 < t) :
    oddZ t = (∑' n : ℕ, (n : ℝ) ^ (-(1 + t))) * (1 - (2 : ℝ) ^ (-(1 + t))) := by
  let f := fun n : ℕ => (n : ℝ) ^ (-(1 + t))
  have h : Function.Injective (fun k : ℕ => 2 * k) := by
    intro k l h
    dsimp only at h
    omega
  have he : Summable (fun k : ℕ => f (2 * k)) := (plain_summable ht).comp_injective h
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    (oddTerm_summable ht).congr (oddTerm_eq t)
  have hev : (∑' k : ℕ, f (2 * k)) = (2 : ℝ) ^ (-(1 + t)) * ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    simp [f, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (k : ℝ))]
  have hs := tsum_even_add_odd (f := f) he ho
  rw [hev] at hs
  have hodd : oddZ t = ∑' k : ℕ, f (2 * k + 1) := tsum_congr (oddTerm_eq t)
  rw [← hodd] at hs
  change oddZ t = (∑' n : ℕ, f n) * _
  linarith

theorem oddZ_product (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∏ p ∈ (N.primesBelow.erase 2), (1 - (p : ℝ)^(-(1+t)))⁻¹)
      atTop (𝓝 (oddZ t)) := by
  rw [oddZ_split ht]
  apply ((plain_product ht).mul_const _).congr'
  filter_upwards [eventually_gt_atTop 2] with N hN
  have h2 : 2 ∈ N.primesBelow := Nat.mem_primesBelow.mpr ⟨hN, Nat.prime_two⟩
  have hne : 1 - (2 : ℝ)^(-(1+t)) ≠ 0 := by
    exact (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).ne'
  rw [← prod_erase_mul _ _ h2, Nat.cast_ofNat, mul_assoc, inv_mul_cancel₀ hne, mul_one]

namespace Kernel

theorem q_two (t : ℝ) : q 2 t = Real.exp (-t) / 2 := by simp [q, rate]

theorem q_odd {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (t : ℝ) :
    q p t = (p : ℝ) ^ (-(1 + t)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [show -(1+t) = -t - 1 by ring, Real.rpow_sub_one hp'.ne', Real.rpow_def_of_pos hp']
  simp [q, rate, hne]

theorem dirs_eq (N : ℕ) : dirs N = (N + 1).primesBelow := by
  ext p
  rw [mem_dirs, Nat.mem_primesBelow, Nat.lt_succ_iff, and_comm]

theorem normFactor_dirs {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    normFactor (dirs N) t = (1 - Real.exp (-t) / 2) /
      ∏ p ∈ (N+1).primesBelow.erase 2, (1 - (p : ℝ)^(-(1+t)))⁻¹ := by
  have h2 : 2 ∈ dirs N := mem_dirs.mpr ⟨Nat.prime_two, hN⟩
  unfold normFactor
  rw [← mul_prod_erase _ _ h2, q_two, dirs_eq, prod_inv_distrib, div_inv_eq_mul]
  congr 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨hne, h⟩ := mem_erase.mp hp
  rw [q_odd (Nat.prime_of_mem_primesBelow h) hne]

/-- The Euler normalizer used in the flux is the reciprocal odd zeta
factor, multiplied by the modified factor at two. -/
theorem Z_eq (ht : 0 < t) : Z t = (1 - Real.exp (-t) / 2) / oddZ t := by
  have h := (oddZ_product ht).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique (normFactor_limit ht.le)
  apply (tendsto_const_nhds.div h (oddZ_pos ht).ne').congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (normFactor_dirs hN t).symm

end Kernel
end Farhi
end
end PartFarhiOddEuler

/-! ## FarhiLogBounds -/
section PartFarhiLogBounds
/-!
# Elementary logarithm bounds

Compare an integer power with a nearby power of two. Applying
`log x ≤ x - 1` to the ratio and its reciprocal gives two rational
bounds in terms of the known bounds for the logarithm of two.
-/

namespace Farhi

theorem log_ratio_le {x : ℝ} (hx : 0 < x) (k m : ℕ) :
    (k : ℝ) * Real.log x - (m : ℝ) * Real.log 2 ≤ x ^ k / (2 : ℝ) ^ m - 1 := by
  rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div (by positivity) (by positivity)]
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem log_ratio_ge {x : ℝ} (hx : 0 < x) (k m : ℕ) :
    (m : ℝ) * Real.log 2 - (k : ℝ) * Real.log x ≤ (2 : ℝ) ^ m / x ^ k - 1 := by
  rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div (by positivity) (by positivity)]
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem log_three_gt : 1.09 < Real.log 3 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 3) 12 19
  norm_num at h
  linarith [Real.log_two_gt_d9]

theorem log_three_lt : Real.log 3 < 1.10 := by
  have h := log_ratio_le (by norm_num : (0 : ℝ) < 3) 12 19
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem log_four_gt : 1.38 < Real.log 4 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9]

theorem log_five_lt : Real.log 5 < 1.61 := by
  have h := log_ratio_le (by norm_num : (0 : ℝ) < 5) 3 7
  norm_num at h
  linarith [Real.log_two_lt_d9]

end Farhi
end PartFarhiLogBounds

/-! ## FarhiCrossLog -/
section PartFarhiCrossLog
/-!
# Prime powers in the logarithm of the odd Euler product

We bound the logarithmic remainder one prime at a time. At the small
primes we keep the second and third powers explicitly. For the rest
the second power and a geometric denominator suffice.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross
open Transform

def loss (u : ℝ) := -Real.log (1-u) - u

theorem loss_lower {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : u^2 / 2 ≤ loss u := by
  have hs := log_sum hu hu'
  have h := hs.summable.sum_le_tsum (range 2) (fun i _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num [sum_range_succ] at h
  unfold loss
  linarith

theorem loss_nonneg {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : 0 ≤ loss u :=
  (show 0 ≤ u^2 / 2 by positivity).trans (loss_lower hu hu')

private theorem log_tail {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (m : ℕ) :
    -Real.log (1-u) ≤ (∑ i ∈ range m, u^(i+1) / ((i : ℝ)+1)) +
      u^(m+1) / (((m : ℝ)+1) * (1-u)) := by
  have hs := (hasSum_nat_add_iff' m).mpr (log_sum hu hu')
  have hg := (hasSum_geometric_of_lt_one hu hu').mul_left
    (u^(m+1) / ((m : ℝ)+1))
  have hle := hasSum_le (f := fun i : ℕ => u^(i+m+1) / (((i+m : ℕ) : ℝ)+1))
    (fun i => show _ ≤ u^(m+1) / ((m : ℝ)+1) * u^i by
      dsimp only
      rw [div_mul_eq_mul_div, ← pow_add, show m+1+i = i+m+1 by omega, Nat.cast_add]
      gcongr
      linarith [show 0 ≤ (i : ℝ) by positivity]) hs hg
  rw [← div_eq_mul_inv, div_div] at hle
  linarith

theorem loss_upper {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    loss u ≤ u^2 / (2*(1-u)) := by
  have h := log_tail hu hu' 1
  norm_num [sum_range_succ] at h
  unfold loss
  linarith

theorem q_pos {p : ℕ} (hp : p.Prime) (t : ℝ) : 0 < q p t := by
  have h := hp.pos
  unfold q
  positivity

theorem q_le {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    q p t ≤ 1 / (p : ℝ) := by
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

private theorem one_div_lt_one {x : ℝ} (hx : 1 < x) : 1 / x < 1 := by
  simpa using one_div_lt_one_div_of_lt zero_lt_one hx

theorem q_lt {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) : q p t < 1 :=
  (q_le hp ht).trans_lt (one_div_lt_one (by exact_mod_cast hp.one_lt))

def err (p : ℕ) (t : ℝ) :=
  q p t ^ 2 / 2 + q p t ^ 3 / 3 + q p t ^ 4 / (4 * (1 - 1 / (p : ℝ)))

theorem loss_small {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    loss (q p t) ≤ err p t := by
  have h := log_tail (q_pos hp t).le (q_lt hp ht) 3
  norm_num [sum_range_succ] at h
  unfold loss err
  refine le_trans (b := q p t ^ 2 / 2 + q p t ^ 3 / 3 + q p t ^ 4 / (4 * (1 - q p t))) ?_ ?_
  · linarith
  have hden : 0 < 1 - 1 / (p : ℝ) :=
    sub_pos.mpr (one_div_lt_one (by exact_mod_cast hp.one_lt))
  gcongr
  exact q_le hp ht

theorem loss_large {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t)
    (hl : 2.83 ≤ Real.log p) :
    loss (q p t) ≤ decay 5.66 t / (2 * (p : ℝ) * (p-1)) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp'
  have hden := sub_pos.mpr (one_div_lt_one hp')
  calc
    _ ≤ q p t ^ 2 / (2*(1 - 1 / (p : ℝ))) := by
      refine le_trans (loss_upper (q_pos hp t).le (q_lt hp ht)) ?_
      gcongr
      exact q_le hp ht
    _ = decay (Real.log p + Real.log p) t / (2 * (p : ℝ) * (p-1)) := by
      rw [q_eq hp, decay_add]
      have hp1 := sub_pos.mpr hp'
      field_simp
    _ ≤ _ := by
      have hp1 := sub_pos.mpr hp'
      unfold decay
      gcongr
      linarith

end Farhi.Cross
end
end PartFarhiCrossLog

/-! ## FarhiCrossRemainder -/
section PartFarhiCrossRemainder
/-!
# Summing the prime-power errors

Beyond 15 we allow all odd integers. The resulting error coefficients
are bounded by consecutive differences of `1 / (4 * (2*k + 15))`.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross
open Transform

def small : Finset ℕ := {3, 5, 7, 11, 13}

theorem small_prime {p : ℕ} (hp : p ∈ small) : p.Prime := by
  simp only [small, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem small_mem {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hlt : p < 17) :
    p ∈ small := by
  have h : ∀ n : Fin 17, n.val.Prime → n.val ≠ 2 → n.val ∈ small := by decide
  exact h ⟨p,hlt⟩ hp hne

def R (t : ℝ) := (∑ p ∈ small, err p t) + decay 5.66 t * (1/60)

private def coeff (k : ℕ) := 1 / (4 * (2 * (k : ℝ) + 15))

private theorem coeff_diff (k : ℕ) : 0 ≤ coeff k - coeff (k+1) := by
  unfold coeff
  apply sub_nonneg.mpr
  push_cast
  gcongr
  linarith

private theorem coeff_sum (s : Finset ℕ) :
    (∑ k ∈ s, (coeff k - coeff (k+1))) ≤ 1 / 60 := by
  let N := s.sup id + 1
  have hs : s ⊆ range N := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hk))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => coeff_diff i)) ?_
  rw [sum_range_sub']
  apply le_trans (sub_le_self _ (show 0 ≤ coeff N by unfold coeff; positivity))
  norm_num [coeff]

private def idx (p : ℕ) := (p-17) / 2

private theorem idx_eq {p : ℕ} (hp : p.Prime) (hle : 17 ≤ p) :
    p = 2 * idx p + 17 := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  unfold idx
  omega

private theorem log_large {p : ℕ} (hle : 17 ≤ p) : 2.83 ≤ Real.log p := by
  refine le_trans ?_ (Real.log_le_log (by norm_num : (0 : ℝ) < 17) (by exact_mod_cast hle))
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 17) 1 4
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem single_large {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) (hle : 17 ≤ p) :
    loss (q p t) ≤ decay 5.66 t * (coeff (idx p) - coeff (idx p + 1)) := by
  refine le_trans (loss_large hp ht (log_large hle)) ?_
  have hcoef : ∀ k : ℕ, 1 / (2 * (2*(k : ℝ)+17) * (2*(k : ℝ)+17-1))
      ≤ coeff k - coeff (k+1) := by
    intro k
    have hk : (0 : ℝ) ≤ k := by positivity
    have hp : 0 < 2*(k : ℝ)+17-1 := by linarith
    unfold coeff
    push_cast
    field_simp
    nlinarith
  have he : (p : ℝ) = 2*(idx p : ℝ)+17 := by exact_mod_cast idx_eq hp hle
  rw [he, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hcoef (idx p)) (Real.exp_pos _).le

private theorem large_sum {t : ℝ} (ht : 0 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 17 ≤ p) :
    (∑ p ∈ s, loss (q p t)) ≤ decay 5.66 t * (1 / 60) := by
  have hinj : Set.InjOn idx s := by
    intro p hp r hr he
    obtain ⟨h₁,h₂⟩ := hs p hp
    obtain ⟨h₃,h₄⟩ := hs r hr
    exact (idx_eq h₁ h₂).trans (by rw [he, ← idx_eq h₃ h₄])
  have hbound := mul_le_mul_of_nonneg_left (coeff_sum (s.image idx))
    (show 0 ≤ decay 5.66 t from (Real.exp_pos _).le)
  rw [sum_image hinj, mul_sum] at hbound
  apply le_trans _ hbound
  exact sum_le_sum fun p hp => single_large ht (hs p hp).1 (hs p hp).2

theorem loss_sum_le {t : ℝ} (ht : 0 < t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) : (∑ p ∈ s, loss (q p t)) ≤ R t := by
  unfold R
  rw [← sum_filter_add_sum_filter_not s (fun p => p < 17)]
  apply add_le_add
  · have hsub : s.filter (fun p => p < 17) ⊆ small := by
      intro p hp
      obtain ⟨h, h'⟩ := mem_filter.mp hp
      exact small_mem (hs p h).1 (hs p h).2 h'
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · exact sum_le_sum fun p hp => loss_small (small_prime (hsub hp)) ht
    · intro p hp _
      have h := small_prime hp
      exact le_trans (loss_nonneg (q_pos h t).le (q_lt h ht)) (loss_small h ht)
  · apply large_sum ht
    intro p hp
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1, le_of_not_gt h'⟩

end Farhi.Cross
end
end PartFarhiCrossRemainder

/-! ## FarhiCrossEuler -/
section PartFarhiCrossEuler
/-!
# A pointwise prime-sum enclosure

Taking logarithms of finite Euler products isolates the higher prime
powers. The estimates in this module pass those comparisons to the limit.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Cross
open Transform

private theorem series_lim {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, q p t) atTop (𝓝 (primeSeries t)) := by
  let f : ℕ → ℝ := fun p => q p t
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hs : Summable (primes.indicator f) := hf.indicator primes
  have he : primeSeries t = ∑' p, primes.indicator f p := tsum_subtype primes f
  rw [he]
  apply hs.hasSum.tendsto_sum_nat.congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [Nat.primesBelow, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ primes from hp), if_pos hp]
  · rw [Set.indicator_of_notMem (show p ∉ primes from hp), if_neg hp]

private theorem log_lim {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow.erase 2, -Real.log (1 - q p t))
      atTop (𝓝 (Real.log (oddZ t))) := by
  apply ((oddZ_product ht).log (oddZ_pos ht).ne').congr'
  refine Eventually.of_forall fun N => ?_
  dsimp only
  rw [Real.log_prod]
  · exact sum_congr rfl fun p _ => Real.log_inv _
  · intro p hp
    have hP := Nat.prime_of_mem_primesBelow (mem_erase.mp hp).2
    exact (inv_pos.mpr (sub_pos.mpr (q_lt hP ht))).ne'

private theorem remainder_lim {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow.erase 2, loss (q p t))
      atTop (𝓝 (Real.log (oddZ t) - (primeSeries t - q 2 t))) := by
  apply ((log_lim ht).sub ((series_lim ht).sub_const (q 2 t))).congr'
  filter_upwards [eventually_gt_atTop 2] with N hN
  have h2 := Nat.mem_primesBelow.mpr ⟨hN, Nat.prime_two⟩
  have he := sum_erase_add N.primesBelow (fun p => q p t) h2
  rw [← he, add_sub_cancel_right, ← sum_sub_distrib]
  rfl

theorem prime_lower {t : ℝ} (ht : 0 < t) :
    q 2 t + Real.log (oddZ t) - R t ≤ primeSeries t := by
  have h : Real.log (oddZ t) - (primeSeries t - q 2 t) ≤ R t := by
    refine le_of_tendsto (remainder_lim ht) (Eventually.of_forall fun N =>
      loss_sum_le ht _ ?_)
    intro p hp
    obtain ⟨hne, h⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primesBelow h, hne⟩
  linarith

theorem prime_upper {t : ℝ} (ht : 0 < t) :
    primeSeries t ≤ q 2 t + Real.log (oddZ t) - q 3 t ^ 2 / 2 := by
  have h : q 3 t ^ 2 / 2 ≤ Real.log (oddZ t) - (primeSeries t - q 2 t) := by
    refine ge_of_tendsto (remainder_lim ht) ?_
    filter_upwards [eventually_gt_atTop 3] with N hN
    have h3 : 3 ∈ N.primesBelow.erase 2 := mem_erase.mpr
      ⟨by decide, Nat.mem_primesBelow.mpr ⟨hN, Nat.prime_three⟩⟩
    refine le_trans (loss_lower (q_pos Nat.prime_three t).le (q_lt Nat.prime_three ht))
      (single_le_sum (f := fun p => loss (q p t)) ?_ h3)
    intro p hp
    have hP := Nat.prime_of_mem_primesBelow (mem_erase.mp hp).2
    exact loss_nonneg (q_pos hP t).le (q_lt hP ht)
  linarith

end Farhi.Cross
end
end PartFarhiCrossEuler

/-! ## FarhiCrossIntegral -/
section PartFarhiCrossIntegral
/-! Integrals of the small prime powers and of the remaining majorant. -/

noncomputable section
open Finset
namespace Farhi.Cross
open Transform

private theorem power_decay (k : ℕ) (a t : ℝ) : decay a t ^ k = decay (k * a) t := by
  unfold decay
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem q_int {p : ℕ} (hp : p.Prime) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Integral (fun t => decay h t * q p t ^ k)
      ((1 / (p : ℝ)) ^ k * (1 / (h + k * Real.log p))) := by
  have hlog := log_pos hp.two_le
  have ha : 0 < h + k * Real.log p := by positivity
  refine ((basic_int ha).scale ((1 / (p : ℝ))^k)).congr (fun t => ?_) rfl
  rw [decay_add, q_eq hp, mul_pow, power_decay]
  ring

def cost (p l : ℝ) :=
  1/2 * ((1/p)^2 * (1 / (0.78 + 2*l))) +
  1/3 * ((1/p)^3 * (1 / (0.78 + 3*l))) +
  (1 / (4 * (1 - 1/p))) * ((1/p)^4 * (1 / (0.78 + 4*l)))

private theorem err_int {p : ℕ} (hp : p.Prime) :
    Integral (fun t => decay 0.78 t * err p t) (cost p (Real.log p)) := by
  have h := q_int hp (by norm_num : (0:ℝ) < 0.78)
  have hi := (((h 2).scale (1/2)).add ((h 3).scale (1/3))).add
    ((h 4).scale (1 / (4 * (1 - 1/(p : ℝ)))))
  refine hi.congr (fun t => ?_) ?_
  · unfold err
    ring
  · unfold cost
    push_cast
    rfl

private theorem err_sum_int (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Integral (fun t => decay 0.78 t * ∑ p ∈ s, err p t)
      (∑ p ∈ s, cost p (Real.log p)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
    exact ⟨by simp [MeasureTheory.IntegrableOn], by simp⟩
  | @insert p s hp ih =>
    have h := (err_int (hs p (mem_insert_self p s))).add
      (ih fun q hq => hs q (mem_insert_of_mem hq))
    simpa only [sum_insert hp, mul_add] using h

def Rvalue := (∑ p ∈ small, cost p (Real.log p)) + 1/60 * (1 / (0.78 + 5.66))

theorem R_int : Integral (fun t => decay 0.78 t * R t) Rvalue := by
  have h := err_sum_int small (fun _ => small_prime)
  refine (h.add ((basic_int (show (0 : ℝ) < 0.78 + 5.66 by norm_num)).scale (1/60))).congr
    (fun t => ?_) rfl
  rw [R, decay_add]
  ring

private theorem cost_le {p l : ℝ} (hp : 1 < p) (hl : 0 ≤ l)
    (h : l ≤ Real.log p) : cost p (Real.log p) ≤ cost p l := by
  have hp' := zero_lt_one.trans hp
  have hpos : 0 < 1 - 1 / p := sub_pos.mpr (by
    simpa using (one_div_lt_one_div_of_lt zero_lt_one hp))
  unfold cost
  gcongr

private theorem log5 : 1.60 ≤ Real.log 5 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 5) 3 7
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem log7 : 1.94 ≤ Real.log 7 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 7) 4 11
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem log11 : 2.39 ≤ Real.log 11 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 11) 2 7
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem log13 : 2.56 ≤ Real.log 13 := by
  have h := log_ratio_ge (by norm_num : (0 : ℝ) < 13) 3 11
  norm_num at h
  linarith [Real.log_two_gt_d9]

theorem R_upper : Rvalue ≤ 0.03453 := by
  have he : ∀ f : ℕ → ℝ, (∑ p ∈ small, f p) =
      f 3 + (f 5 + (f 7 + (f 11 + f 13))) := by
    intro f
    norm_num [small, sum_insert]
  unfold Rvalue
  rw [he]
  push_cast
  apply le_trans (add_le_add (add_le_add
    (cost_le (by norm_num) (by norm_num) log_three_gt.le) (add_le_add
    (cost_le (by norm_num) (by norm_num) log5) (add_le_add
    (cost_le (by norm_num) (by norm_num) log7) (add_le_add
    (cost_le (by norm_num) (by norm_num) log11)
    (cost_le (by norm_num) (by norm_num) log13))))) le_rfl)
  norm_num [cost]

end Farhi.Cross
end
end PartFarhiCrossIntegral

/-! ## FarhiTaylor -/
section PartFarhiTaylor
/-!
# A Taylor coefficient test for real exponential sums

For an integer triple `(u, a, b)`, use the summand `(a + b x) exp(u x)`.
Its coefficient of degree `n+1`, multiplied by `(n+1)!`, is
`(a u + (n+1) b) u^n`. The test checks the constant and the first
fifteen degrees exactly. A single lower bound at degree sixteen
controls all higher degrees.
-/

noncomputable section
namespace Farhi.Taylor

structure Term where
  u : ℕ
  a : ℤ
  b : ℤ
deriving DecidableEq

def eval (x : ℝ) (t : Term) : ℝ := (t.a + t.b*x) * Real.exp (t.u*x)

def coeff (n : ℕ) (t : Term) : ℤ := (t.a * t.u + ((n : ℤ)+1) * t.b) * (t.u : ℤ)^n

def low (v : ℕ) (t : Term) : ℤ :=
  (min 0 (t.a * t.u) + 16 * (if t.u = v then t.b else min 0 t.b)) * (t.u : ℤ)^15

def total {α : Type} [AddMonoid α] (L : List Term) (f : Term → α) := (L.map f).sum

@[simp] theorem total_nil {α : Type} [AddMonoid α] (f : Term → α) : total [] f = 0 := rfl

@[simp] theorem total_cons {α : Type} [AddMonoid α] (t : Term) (L : List Term) (f : Term → α) :
    total (t :: L) f = f t + total L f := by simp [total]

def valid (v : ℕ) (L : List Term) : Bool :=
  L.all (fun t => decide (t.u ≤ v)) &&
  decide (total L Term.a = 0) &&
  decide (0 ≤ total L (low v)) &&
  (List.range 15).all (fun n => decide (0 ≤ total L (coeff n)))

/-- Estimate one term at degree `j+16` by comparing the base with the greatest base.
Only terms with this greatest base can contribute a positive lower bound. -/
private theorem estimate (v : ℕ) (t : Term) (hu : t.u ≤ v) (j : ℕ) :
    ((j:ℤ) + 16) * (v:ℤ)^j * low v t ≤ 16 * coeff (j+15) t := by
  let A := t.a * (t.u:ℤ)
  let B := if t.u = v then t.b else min 0 t.b
  let C := min 0 A + 16 * B
  have ha : ((j:ℤ)+16) * min 0 A ≤ 16 * A := by
    have hj : 0 ≤ (j:ℤ) := by positivity
    linarith only [mul_nonpos_of_nonneg_of_nonpos hj (min_le_left (0:ℤ) A), min_le_right (0:ℤ) A]
  have hb : B ≤ t.b := by
    unfold B
    split
    · exact le_rfl
    · exact min_le_right _ _
  have hc : ((j:ℤ)+16) * C ≤ 16 * (A + ((j:ℤ)+16)*t.b) := by
    unfold C
    linarith only [ha, mul_le_mul_of_nonneg_left hb (by positivity : (0:ℤ) ≤ j + 16)]
  have hv : (v:ℤ)^j * C ≤ (t.u:ℤ)^j * C := by
    by_cases h : t.u = v
    · rw [h]
    · have hc' : C ≤ 0 := by
        unfold C B
        rw [if_neg h]
        linarith only [min_le_left (0:ℤ) A, min_le_left (0:ℤ) t.b]
      exact mul_le_mul_of_nonpos_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _) hc'
  calc
    _ = (((j:ℤ)+16) * (t.u:ℤ)^15) * ((v:ℤ)^j * C) := by unfold C A B low; ring
    _ ≤ (((j:ℤ)+16) * (t.u:ℤ)^15) * ((t.u:ℤ)^j * C) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (t.u:ℤ)^(j+15) * (((j:ℤ)+16) * C) := by rw [pow_add]; ring
    _ ≤ (t.u:ℤ)^(j+15) * (16 * (A + ((j:ℤ)+16)*t.b)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold coeff A; push_cast; ring

private theorem estimate_total (v : ℕ) (L : List Term) (hu : ∀ t ∈ L, t.u ≤ v) (j : ℕ) :
    ((j:ℤ) + 16) * (v:ℤ)^j * total L (low v) ≤ 16 * total L (coeff (j+15)) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [total_cons, total_cons, mul_add, mul_add]
    exact add_le_add (estimate v t (hu _ (by simp)) j) (ih (fun s hs => hu s (by simp [hs])))

private theorem term_series (t : Term) (x : ℝ) :
    HasSum (fun n : ℕ => (coeff n t : ℝ) * x^(n+1) / (n+1).factorial)
      (eval x t - t.a) := by
  have he : HasSum (fun n : ℕ => ((t.u:ℝ)*x)^n / n.factorial) (Real.exp (t.u*x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have he' := (hasSum_nat_add_iff' 1).mpr he
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at he'
  have hs := (he'.mul_left (t.a:ℝ)).add (he.mul_left ((t.b:ℝ)*x))
  rw [show eval x t - t.a = (t.a:ℝ)*(Real.exp (t.u*x)-1) + (t.b:ℝ)*x*Real.exp (t.u*x)
    by unfold eval; ring]
  refine hs.congr_fun fun n => ?_
  unfold coeff
  rw [Nat.factorial_succ, mul_pow, pow_succ, pow_succ, mul_pow]
  push_cast
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  field_simp

private theorem list_series (L : List Term) (x : ℝ) :
    HasSum (fun n : ℕ => ((total L (coeff n) : ℤ) : ℝ) * x^(n+1) / (n+1).factorial)
      (total L (eval x) - total L Term.a) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [total_cons, Int.cast_add]
    rw [add_sub_add_comm]
    refine ((term_series t x).add ih).congr_fun fun n => ?_
    rw [add_mul, add_div]

theorem nonneg {v : ℕ} {L : List Term} (h : valid v L = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ total L (eval x) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨hbase, ha⟩, hl⟩, hsmall⟩ := h
  have hcoef (n : ℕ) : 0 ≤ total L (coeff n) := by
    by_cases hn : n < 15
    · exact hsmall n hn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hn)
      have hlarge := estimate_total v L hbase j
      have hz := mul_nonneg (by positivity : (0:ℤ) ≤ ((j:ℤ)+16)*(v:ℤ)^j) hl
      linarith
  have hs := list_series L x
  rw [ha, Int.cast_zero, sub_zero] at hs
  refine hs.nonneg fun n => ?_
  have hc : 0 ≤ ((total L (coeff n) : ℤ) : ℝ) := by exact_mod_cast hcoef n
  positivity

/-- Clearing a common exponential converts a sum to a polynomial in `exp(-x)`. -/
def poly (x : ℝ) (t : Term) : ℝ := (t.a + t.b*x) * Real.exp (-x)^(600 - t.u)

private theorem poly_eq {L : List Term} (h : ∀ t ∈ L, t.u ≤ 600) (x : ℝ) :
    total L (poly x) = Real.exp (-x)^600 * total L (eval x) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have hu := h t (by simp)
    have he : Real.exp (-x)^(600 - t.u) = Real.exp (-x)^600 * Real.exp (t.u*x) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hu]
      congr 1
      ring
    rw [total_cons, total_cons, ih (fun s hs => h s (by simp [hs]))]
    unfold poly eval
    rw [he]
    ring

theorem poly_nonneg {v : ℕ} {L : List Term} (hv : v ≤ 600)
    (h : valid v L = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ total L (poly x) := by
  have hu : ∀ t ∈ L, t.u ≤ v := by
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  rw [poly_eq (fun t ht => (hu t ht).trans hv)]
  exact mul_nonneg (by positivity) (nonneg h hx)

end Farhi.Taylor
end
end PartFarhiTaylor

/-! ## FarhiEnvelope -/
section PartFarhiEnvelope
/-!
# Reciprocal odd-zeta envelope certificates

Use `x = t / 100`, so the Taylor bases are integers. For each of the
three inequalities Lean checks the coefficient test and verifies the
polynomial identity after clearing the factor `2t` and denominators.
-/

noncomputable section
namespace Farhi
open Taylor

private def termsV : List Term := [
  ⟨500, 0, 1800⟩,
  ⟨491, 0, -2000⟩,
  ⟨462, -30, 0⟩,
  ⟨400, 0, 4200⟩,
  ⟨391, 0, 600⟩,
  ⟨362, 9, 0⟩,
  ⟨300, 0, -1800⟩,
  ⟨291, 0, 1400⟩,
  ⟨262, 21, 0⟩,
  ⟨200, 0, 1800⟩,
  ⟨191, 0, -600⟩,
  ⟨162, -9, 0⟩,
  ⟨91, 0, 600⟩,
  ⟨62, 9, 0⟩]

private theorem checkV : valid 500 termsV = true := by decide +kernel

private theorem identityV (x : ℝ) (hx : 0 < x) :
    total termsV (poly x) = 6000 * x * (1 - V (Real.exp (-(100*x))) * Zplus (100*x)) := by
  have h100 : Real.exp (-(100*x)) = Real.exp (-x)^100 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h109 : Real.exp (-1.09*(100*x)) = Real.exp (-x)^109 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h138 : Real.exp (-1.38*(100*x)) = Real.exp (-x)^138 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  unfold V Zplus
  rw [h100, h109, h138]
  norm_num only [termsV, total_cons, total_nil, poly, Nat.reduceSub, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg]
  field_simp
  ring

theorem V_le {t : ℝ} (ht : 0 < t) : V (Real.exp (-t)) * Zplus t ≤ 1 := by
  have hx : 0 < t / 100 := by positivity
  have h := poly_nonneg (by decide : 500 ≤ 600) checkV hx.le
  rw [identityV _ hx, show (100:ℝ)*(t/100) = t by ring] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private def termsU : List Term := [
  ⟨490, 0, 400⟩,
  ⟨439, 6, 120⟩,
  ⟨400, 0, -1800⟩,
  ⟨300, 0, 1200⟩,
  ⟨290, 0, -600⟩,
  ⟨239, -9, -180⟩,
  ⟨200, 0, -600⟩,
  ⟨190, 0, 400⟩,
  ⟨139, 6, 120⟩,
  ⟨90, 0, -200⟩,
  ⟨39, -3, -60⟩]

private theorem checkU : valid 490 termsU = true := by decide +kernel

private theorem identityU (x : ℝ) (hx : 0 < x) :
    total termsU (poly x) = 1200 * x * (U (Real.exp (-(100*x))) * Zminus (100*x) - 1) := by
  have h100 : Real.exp (-(100*x)) = Real.exp (-x)^100 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h110 : Real.exp (-1.10*(100*x)) = Real.exp (-x)^110 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h161 : Real.exp (-1.61*(100*x)) = Real.exp (-x)^161 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  unfold U Zminus
  rw [h100, h110, h161]
  norm_num only [termsU, total_cons, total_nil, poly, Nat.reduceSub, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg]
  field_simp
  ring

theorem U_ge {t : ℝ} (ht : 0 < t) : 1 ≤ U (Real.exp (-t)) * Zminus t := by
  have hx : 0 < t / 100 := by positivity
  have h := poly_nonneg (by decide : 490 ≤ 600) checkU hx.le
  rw [identityU _ hx, show (100:ℝ)*(t/100) = t by ring] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

private def termsUstar : List Term := [
  ⟨490, 0, 9400⟩,
  ⟨439, 600, 12000⟩,
  ⟨400, 0, -120000⟩,
  ⟨390, 0, 30600⟩,
  ⟨380, 0, -10200⟩,
  ⟨329, -153, -3060⟩,
  ⟨290, 0, -9400⟩,
  ⟨280, 0, 10200⟩,
  ⟨239, -600, -12000⟩,
  ⟨229, 153, 3060⟩,
  ⟨190, 0, -30600⟩,
  ⟨180, 0, 10200⟩,
  ⟨129, 153, 3060⟩,
  ⟨80, 0, -10200⟩,
  ⟨29, -153, -3060⟩]

private theorem checkUstar : valid 490 termsUstar = true := by decide +kernel

private theorem identityUstar (x : ℝ) (hx : 0 < x) :
    total termsUstar (poly x) = 120000 * x * (Ustar (100*x) * Zminus (100*x) - 1) := by
  have h100 : Real.exp (-(100*x)) = Real.exp (-x)^100 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have h110 : Real.exp (-1.10*(100*x)) = Real.exp (-x)^110 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h161 : Real.exp (-1.61*(100*x)) = Real.exp (-x)^161 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  unfold Ustar Zminus
  rw [show (-1.1 : ℝ) = -1.10 by norm_num]
  rw [h100, h110, h161]
  norm_num only [termsUstar, total_cons, total_nil, poly, Nat.reduceSub, Int.cast_ofNat,
    Int.cast_zero, Int.cast_neg]
  field_simp
  ring

theorem Ustar_ge {t : ℝ} (ht : 0 < t) : 1 ≤ Ustar t * Zminus t := by
  have hx : 0 < t / 100 := by positivity
  have h := poly_nonneg (by decide : 490 ≤ 600) checkUstar hx.le
  rw [identityUstar _ hx, show (100:ℝ)*(t/100) = t by ring] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

end Farhi
end
end PartFarhiEnvelope

/-! ## FarhiOddIntegral -/
section PartFarhiOddIntegral
/-!
# Two-sided quadrature bounds for an inverse power

On an interval of length two the integral is bounded below by twice
the value at the midpoint and above by the sum of the endpoint values.
The tangent inequality follows from the elementary exponential and
logarithm inequalities.
-/

noncomputable section
open Set MeasureTheory intervalIntegral
namespace Farhi

private theorem power_tangent {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : a ≤ 0) :
    x ^ a + (x ^ a * a / x) * (y - x) ≤ y ^ a := by
  have h := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos (div_pos hy hx)) ha
  have he := (add_le_add_left h 1).trans (Real.add_one_le_exp _)
  rw [← Real.rpow_def_of_pos (div_pos hy hx), Real.div_rpow hy.le hx.le] at he
  have hm := (le_div_iff₀ (Real.rpow_pos_of_pos hx a)).mp he
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm, congrArg (fun z => x ^ a * a * z) (mul_inv_cancel₀ hx.ne')]

private theorem power_chord {x y a : ℝ} (hx : 0 < x) (hy : y ∈ Icc x (x + 2))
    (ha : a ≤ 0) :
    2 * y ^ a ≤ (x + 2 - y) * x ^ a + (y - x) * (x + 2) ^ a := by
  have hy' := hx.trans_le hy.1
  have h1 := power_tangent hy' hx ha
  have h2 := power_tangent hy' (show 0 < x + 2 by linarith) ha
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hy.2),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hy.1)]

private theorem symmetric_power {x y a : ℝ} (hx : 0 < x) (hy : y ∈ Icc x (x + 2))
    (ha : a ≤ 0) :
    2 * (x + 1) ^ a ≤ y ^ a + (2 * x + 2 - y) ^ a ∧
      y ^ a + (2 * x + 2 - y) ^ a ≤ x ^ a + (x + 2) ^ a := by
  have hz : 2 * x + 2 - y ∈ Icc x (x + 2) := by
    constructor <;> linarith [hy.1, hy.2]
  constructor
  · have h1 : 0 < x + 1 := by linarith
    linarith only [power_tangent h1 (hx.trans_le hy.1) ha,
      power_tangent h1 (hx.trans_le hz.1) ha]
  linarith only [power_chord hx hy ha, power_chord hx hz ha]

/-- Midpoint and trapezoid inequalities on the interval `[x, x + 2]`. -/
theorem power_quadrature {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    2 * (x + 1) ^ (-(1 + t)) ≤ (x ^ (-t) - (x + 2) ^ (-t)) / t ∧
    (x ^ (-t) - (x + 2) ^ (-t)) / t ≤ x ^ (-(1 + t)) + (x + 2) ^ (-(1 + t)) := by
  let a := -(1 + t)
  let f := fun y : ℝ => y ^ a
  have ha : a ≤ 0 := by unfold a; linarith
  have hab : x ≤ x + 2 := by linarith
  have hne : (0 : ℝ) ∉ uIcc x (x + 2) := by
    rw [uIcc_of_le hab]
    exact fun h => hx.not_ge h.1
  have hd1 : 2 * x + 2 - x = x + 2 := by ring
  have hd2 : 2 * x + 2 - (x + 2) = x := by ring
  have hi : IntervalIntegrable f volume x (x + 2) := intervalIntegrable_rpow (.inr hne)
  have hj := (hi.comp_sub_left (2 * x + 2)).symm
  rw [hd1, hd2] at hj
  have hlow := integral_mono_on hab (intervalIntegral.intervalIntegrable_const (c := 2 * (x + 1) ^ a))
    (hi.add hj) (fun y hy => (symmetric_power hx hy ha).1)
  have hupp := integral_mono_on hab (hi.add hj)
    (intervalIntegral.intervalIntegrable_const (c := x ^ a + (x + 2) ^ a))
    (fun y hy => (symmetric_power hx hy ha).2)
  have he : (∫ y in x..(x+2), f y) = (x ^ (-t) - (x + 2) ^ (-t)) / t := by
    unfold f
    rw [integral_rpow (Or.inr ⟨show a ≠ -1 by unfold a; linarith, hne⟩),
      show a + 1 = -t by unfold a; ring, div_neg, ← neg_div, neg_sub]
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hj,
    integral_comp_sub_left f, hd1, hd2, he] at hlow hupp
  unfold a at hlow hupp
  constructor <;> linarith

end Farhi
end
end PartFarhiOddIntegral

/-! ## FarhiOddBounds -/
section PartFarhiOddBounds
/-!
# Bounds for the odd zeta factor

Sum the quadrature inequalities over intervals of length two.
The upper estimate uses intervals starting at 4, and the lower
estimate uses intervals starting at 5.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi
namespace Quadrature

variable {t a : ℝ}

def powerDiff (a t : ℝ) (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) + a) ^ (-t) - (2 * (k : ℝ) + a + 2) ^ (-t)) / t

theorem powerDiff_hasSum (ha : 0 < a) (ht : 0 < t) :
    HasSum (powerDiff a t) (a ^ (-t) / t) := by
  have hpos (k : ℕ) : 0 ≤ powerDiff a t k := by
    apply div_nonneg _ ht.le
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  let f := fun k : ℕ => (2 * (k : ℝ) + a) ^ (-t)
  have he (N : ℕ) : (∑ k ∈ range N, powerDiff a t k) = (a ^ (-t) - f N) / t := by
    calc
      _ = ∑ k ∈ range N, (f k - f (k+1)) / t := by
        refine sum_congr rfl fun k _ => ?_
        unfold f powerDiff
        rw [Nat.cast_add, Nat.cast_one, show 2 * ((k : ℝ) + 1) + a = 2 * k + a + 2 by ring]
      _ = _ := by rw [← sum_div, sum_range_sub' f]; simp [f]
  have hlim : Tendsto f atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ht).comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  simp_rw [he]
  simpa only [sub_zero] using ((hlim.const_sub (a ^ (-t))).div_const t)

theorem tail_hasSum (ht : 0 < t) :
    HasSum (fun k : ℕ => oddTerm t (k+2)) (oddZ t - (1 + (3:ℝ) ^ (-t) / 3)) := by
  have h := (hasSum_nat_add_iff' 2).mpr (oddTerm_summable ht).hasSum
  have h0 : oddTerm t 0 = 1 := by simp [oddTerm]
  have h1 : oddTerm t 1 = (3:ℝ) ^ (-t) / 3 := by
    rw [oddTerm_eq, show -(1+t) = -t - 1 by ring]
    norm_num
    rw [Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0)]
  simpa [oddZ, sum_range_succ, h0, h1] using h

theorem tail_eq (t : ℝ) (k : ℕ) :
    oddTerm t (k + 2) = (2 * (k : ℝ) + 5) ^ (-(1 + t)) := by
  rw [oddTerm_eq]
  push_cast
  congr 1
  ring

theorem tail_upper (ht : 0 < t) :
    oddZ t ≤ 1 + (3 : ℝ) ^ (-t) / 3 + (4 : ℝ) ^ (-t) / (2*t) := by
  have h (k : ℕ) : 2 * oddTerm t (k+2) ≤ powerDiff 4 t k := by
    rw [tail_eq, show 2 * (k : ℝ) + 5 = 2 * k + 4 + 1 by ring]
    exact (power_quadrature (show 0 < 2 * (k : ℝ) + 4 by positivity) ht).1
  have hs := hasSum_le h ((tail_hasSum ht).mul_left 2)
    (powerDiff_hasSum (by norm_num : (0:ℝ) < 4) ht)
  rw [show (4 : ℝ) ^ (-t) / (2*t) = (4 : ℝ) ^ (-t) / t / 2 by ring]
  linarith only [hs]

theorem tail_lower (ht : 0 < t) :
    1 + (3 : ℝ) ^ (-t) / 3 + (1/(2*t) + 1/10) * (5 : ℝ) ^ (-t) ≤ oddZ t := by
  let f := fun k : ℕ => oddTerm t (k + 2)
  have hf : HasSum f (oddZ t - (1 + (3:ℝ) ^ (-t) / 3)) := tail_hasSum ht
  have h (k : ℕ) : powerDiff 5 t k ≤ f k + f (k+1) := by
    unfold f
    rw [tail_eq, tail_eq, Nat.cast_add, Nat.cast_one,
      show 2 * ((k:ℝ) + 1) + 5 = 2 * k + 5 + 2 by ring]
    exact (power_quadrature (show 0 < 2 * (k : ℝ) + 5 by positivity) ht).2
  have hs := hasSum_le h (powerDiff_hasSum (by norm_num : (0:ℝ) < 5) ht)
    (hf.add ((hasSum_nat_add_iff' 1).mpr hf))
  have h0 : f 0 = (5:ℝ) ^ (-t) / 5 := by
    unfold f
    rw [tail_eq, Nat.cast_zero, mul_zero, zero_add, show -(1+t) = -t - 1 by ring,
      Real.rpow_sub_one (by norm_num : (5:ℝ) ≠ 0)]
  rw [sum_range_one, h0] at hs
  rw [show (1 / (2 * t) + 1 / 10) * (5:ℝ) ^ (-t) =
    (5:ℝ) ^ (-t) / t / 2 + (5:ℝ) ^ (-t) / 10 by ring]
  linarith only [hs]

theorem exp_le {x b : ℝ} (hx : 0 < x) (hb : Real.log x ≤ b) (ht : 0 < t) :
    Real.exp (-b * t) ≤ x ^ (-t) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb ht.le]

theorem le_exp {x b : ℝ} (hx : 0 < x) (hb : b ≤ Real.log x) (ht : 0 < t) :
    x ^ (-t) ≤ Real.exp (-b * t) := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb ht.le]

end Quadrature

theorem oddZ_le_Zplus {t : ℝ} (ht : 0 < t) : oddZ t ≤ Zplus t := by
  refine (Quadrature.tail_upper ht).trans ?_
  have h3 := Quadrature.le_exp (by norm_num) log_three_gt.le ht
  have h4 := Quadrature.le_exp (by norm_num) log_four_gt.le ht
  unfold Zplus
  gcongr

theorem Zminus_le_oddZ {t : ℝ} (ht : 0 < t) : Zminus t ≤ oddZ t := by
  refine le_trans ?_ (Quadrature.tail_lower ht)
  have h3 := Quadrature.exp_le (by norm_num) log_three_lt.le ht
  have h5 := Quadrature.exp_le (by norm_num) log_five_lt.le ht
  unfold Zminus
  gcongr

theorem Zminus_pos {t : ℝ} (ht : 0 < t) : 0 < Zminus t := by
  unfold Zminus
  positivity

end Farhi
end
end PartFarhiOddBounds

/-! ## FarhiOddEnvelope -/
section PartFarhiOddEnvelope
/-!
# The three reciprocal zeta estimates

Combine the quadrature bounds with the checked polynomial certificates.
-/

noncomputable section
namespace Farhi

theorem V_le_inv {t : ℝ} (ht : 0 < t) : V (Real.exp (-t)) ≤ 1 / oddZ t := by
  have hp := oddZ_pos ht
  have hu := oddZ_le_Zplus ht
  exact ((le_div_iff₀ (hp.trans_le hu)).mpr (V_le ht)).trans (one_div_le_one_div_of_le hp hu)

theorem inv_le_U {t : ℝ} (ht : 0 < t) : 1 / oddZ t ≤ U (Real.exp (-t)) := by
  have hp := Zminus_pos ht
  exact (one_div_le_one_div_of_le hp (Zminus_le_oddZ ht)).trans
    ((div_le_iff₀ hp).mpr (U_ge ht))

theorem inv_le_Ustar {t : ℝ} (ht : 0 < t) : 1 / oddZ t ≤ Ustar t := by
  have hp := Zminus_pos ht
  exact (one_div_le_one_div_of_le hp (Zminus_le_oddZ ht)).trans
    ((div_le_iff₀ hp).mpr (Ustar_ge ht))

end Farhi
end
end PartFarhiOddEnvelope

/-! ## FarhiCrossing -/
section PartFarhiCrossing
/-!
# A certified enclosure of the prime crossing

The odd Euler product is squeezed between elementary functions. After
taking logarithms, the same baseline term occurs at both endpoints.
The error bounds use only eight terms of the baseline series and five
small odd primes, with rigorous bounds for both tails.
-/

noncomputable section
namespace Farhi
namespace Cross
open Transform

private def correction (a c t : ℝ) := c * decay a t * (1 - x t)

private theorem corr_int {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (c : ℝ) :
    Integral (fun t => decay h t * correction a c t)
      (c * (1 / (h+a) - 1 / (h+a+1))) := by
  have hs := add_pos hh ha
  refine (((basic_int hs).sub (basic_int (show 0 < h+a+1 by positivity))).scale c).congr
    (fun t => ?_) rfl
  rw [correction, decay_one, decay_add]
  ring

private theorem logarithm_lower {t : ℝ} (ht : 0 < t) :
    -Real.log (1 - x t ^ 2) + correction 1.10 0.255 t ≤ Real.log (oddZ t) := by
  have hx := x_pos t
  have hx' := x_lt ht
  have hv : 0 < 1 - x t ^ 2 := sub_pos.mpr (pow_lt_one₀ hx.le hx' (by decide))
  have hc : correction 1.10 0.255 t < 1 := by
    have h1 : decay 1.10 t < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (by norm_num) ht)
    have h2 : 0 < decay 1.10 t := Real.exp_pos _
    unfold correction
    nlinarith
  have he : Ustar t = (1 - x t^2) * (1 - correction 1.10 0.255 t) := by
    norm_num [Ustar, x, correction, decay]
  have h := Real.log_le_log (one_div_pos.mpr (oddZ_pos ht)) (inv_le_Ustar ht)
  rw [one_div, Real.log_inv, he, Real.log_mul hv.ne' (sub_pos.mpr hc).ne'] at h
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hc)]

private theorem logarithm_upper {t : ℝ} (ht : 0 < t) :
    Real.log (oddZ t) ≤ -Real.log (1 - x t ^ 2) + correction 1 (12/37) t := by
  have hx := x_pos t
  have hx' := x_lt ht
  have hv : 0 < 1 - x t ^ 2 := sub_pos.mpr (pow_lt_one₀ hx.le hx' (by decide))
  let u := 0.3 * x t * (1 - x t)
  have hu : 0 ≤ u := by unfold u; exact mul_nonneg (by positivity) (sub_nonneg.mpr hx'.le)
  have hu' : 37/40 ≤ 1-u := by unfold u; nlinarith [sq_nonneg (x t - 1/2)]
  have hp : 0 < 1-u := lt_of_lt_of_le (by norm_num) hu'
  have he : V (Real.exp (-t)) = (1 - x t^2) * (1-u) := by
    unfold V u x
    ring
  have hV : 0 < V (Real.exp (-t)) := he.symm ▸ mul_pos hv hp
  have h := Real.log_le_log hV (V_le_inv ht)
  rw [one_div, Real.log_inv, he, Real.log_mul hv.ne' hp.ne'] at h
  have hlog : -Real.log (1-u) ≤ correction 1 (12/37) t := by
    have h₀ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h₀
    calc
      _ ≤ (1-u)⁻¹ - 1 := h₀
      _ = u / (1-u) := by field_simp; ring
      _ ≤ u / (37/40) := by gcongr
      _ = _ := by
        have he' : decay 1 t = x t := by simp [decay, x]
        rw [correction, he']
        unfold u
        ring
  linarith

private theorem two_int {h : ℝ} (hh : 0 < h) :
    Integral (fun t => decay h t * q 2 t) ((1/2) * (1/(h + Real.log 2))) := by
  simpa using q_int Nat.prime_two hh 1

theorem crossing_left_aux : 1 < piSum 0.78 := by
  have hh : (0 : ℝ) < 0.78 := by norm_num
  have h := (((two_int hh).add ((J_int hh.le).add
    (corr_int hh (by norm_num : (0 : ℝ) < 1.10) 0.255))).sub R_int).le
      (prime_int hh.le) (by
        intro t ht
        have hlo := logarithm_lower ht
        have hp := prime_lower ht
        rw [← mul_add, ← mul_add, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  have h2 : 1 / ((0.78 : ℝ) + 0.693148) ≤ 1 / (0.78 + Real.log 2) := by
    have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    gcongr
    linarith [Real.log_two_lt_d9]
  linarith only [h, h2, J_lower, R_upper]

theorem crossing_right_aux : piSum 0.90 < 1 := by
  have hh : (0 : ℝ) < 0.90 := by norm_num
  have h := (prime_int hh.le).le (((two_int hh).add ((J_int hh.le).add
    (corr_int hh (by norm_num : (0 : ℝ) < 1) (12/37)))).sub
      ((q_int Nat.prime_three hh 2).scale (1/2))) (by
        intro t ht
        have hup := logarithm_upper ht
        have hp := prime_upper ht
        rw [← mul_add, ← mul_add, mul_left_comm (1/2 : ℝ), ← mul_sub]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  push_cast at h
  have h2 : 1 / ((0.90 : ℝ) + Real.log 2) ≤ 1 / (0.90 + 0.693) := by
    gcongr
    linarith [Real.log_two_gt_d9]
  have h3 : 1 / ((0.90 : ℝ) + 2 * 1.10) ≤ 1 / (0.90 + 2 * Real.log 3) := by
    have hp := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    gcongr
    exact log_three_lt.le
  linarith only [h, h2, h3, J_upper]

end Cross

theorem crossing_left : 1 < piSum 0.78 := Cross.crossing_left_aux

theorem crossing_right : piSum 0.90 < 1 := Cross.crossing_right_aux

theorem crossing_enclosed : ∃ t, 0.78 < t ∧ t < 0.90 ∧ piSum t = 1 :=
  crossing crossing_left crossing_right

end Farhi
end
end PartFarhiCrossing

/-! ## FarhiProductFlow -/
section PartFarhiProductFlow
/-!
# The product flow on the divisibility order

Take the cutoff to infinity for a fixed finite set of outgoing
directions. The resulting inequality at the root supplies total
budget at most one. At non-root vertices, express the same inequality
in terms of destinations instead of prime multipliers.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Kernel

variable {m n p : ℕ}

theorem eventually_dirs {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∀ᶠ N in atTop, S ⊆ dirs N := by
  filter_upwards [eventually_ge_atTop (S.sup id)] with N hN
  intro p hp
  exact mem_dirs.mpr ⟨hS p hp, (Finset.le_sup (f := id) hp).trans hN⟩

theorem outgoing_bound (hn : 0 < n) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, cost Z n p ≤
      (if n = 1 then 1 else 0) + ∑ p ∈ n.primeFactors, cost Z (n / p) p := by
  have ho := tendsto_finset_sum
    (f := fun p N => cost (normFactor (dirs N)) n p) (a := fun p => cost Z n p)
    S (fun p hp => cost_limit hn (hS p hp))
  have hi := tendsto_finset_sum
    (f := fun p N => cost (normFactor (dirs N)) (n / p) p)
    (a := fun p => cost Z (n / p) p) n.primeFactors
    (fun p hp => cost_limit (cofactor hn (Nat.mem_primeFactors.mp hp).2.1).1
      (Nat.mem_primeFactors.mp hp).1)
  apply le_of_tendsto_of_tendsto ho (hi.const_add _)
  have hfac : ∀ p ∈ n.primeFactors, Nat.Prime p :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  filter_upwards [eventually_dirs hfac, eventually_dirs hS] with N h1 h2
  exact finite_bound (dirs_prime N) hn h1 h2

/-- The finite prime budgets have total mass at most one. -/
theorem root (Q : Finset ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) : ∑ p ∈ Q, r p ≤ 1 := by
  simpa [r] using outgoing_bound (n := 1) (by decide) hQ

theorem E_nonneg (m n : ℕ) : 0 ≤ E m n := by
  unfold E
  split
  · next h => exact cost_nonneg (by omega) h.2.2
  exact le_rfl

theorem E_support (m n : ℕ) (h : E m n ≠ 0) : 2 ≤ m ∧ m ∣ n ∧ m < n := by
  unfold E at h
  split at h
  · next hn =>
    have h2 := hn.2.2.two_le
    have he := Nat.div_mul_cancel hn.2.1
    have hle := Nat.mul_le_mul_right m h2
    omega
  exact (h rfl).elim

/-- Reindex a finite row by the prime multipliers that occur. -/
theorem destinations_bound (hm : 2 ≤ m) (S : Finset ℕ) :
    ∑ n ∈ S, E m n ≤ ∑ p ∈ m.primeFactors, cost Z (m / p) p := by
  let T := S.filter (fun n => 2 ≤ m ∧ m ∣ n ∧ (n / m).Prime)
  let Q := T.image (fun n => n / m)
  have hQ : ∀ p ∈ Q, Nat.Prime p := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hn).2.2.2
  have he : (∑ n ∈ S, E m n) = ∑ p ∈ Q, cost Z m p := by
    unfold E Q
    rw [← sum_filter, sum_image]
    intro a ha b hb h
    change a / m = b / m at h
    have he := congrArg (fun x => x * m) h
    simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2.2.1,
      Nat.div_mul_cancel (mem_filter.mp hb).2.2.1] using he
  rw [he]
  simpa [show m ≠ 1 by omega] using outgoing_bound (n := m) (by omega) hQ

/-- The integral kernel defines a nonnegative, conservative flow. -/
theorem flow : Flow E r := by
  refine ⟨E_nonneg, E_support, ?_, ?_⟩
  · intro p hp S
    simpa [hp.primeFactors, Nat.div_self hp.pos, r] using destinations_bound hp.two_le S
  · intro n hn hc S
    rw [incoming_eq hn hc]
    exact destinations_bound hn S

end Farhi.Kernel
end
end PartFarhiProductFlow

/-! ## FarhiPrimeFactors -/
section PartFarhiPrimeFactors
/-!
# The bounds at a single odd prime

Write out the three densities arriving at the prime and at twice
that prime. The term `log p / (1 - q p t)` is at most
`log p + 0.55 * exp (-t)`, using the estimate for the logarithm of 3.
-/

noncomputable section
namespace Farhi.Kernel
open Transform

variable {p : ℕ} {t : ℝ}

private theorem x_range (ht : 0 < t) : 0 < x t ∧ x t ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩

theorem log_prime_ge_one (hp2 : 2 < p) : 1 ≤ Real.log p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  exact (by linarith [log_three_gt] : (1 : ℝ) ≤ Real.log 3).trans
    (Real.log_le_log (by norm_num) h3)

theorem log_prime_upper (hp2 : 2 < p) : Real.log p ≤ 0.55 * ((p : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp : (0 : ℝ) < p := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (p : ℝ) / 3 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  linarith [log_three_lt]

theorem q_log (hp2 : 2 < p) (t : ℝ) : (p : ℝ) * q p t = decay (Real.log p) t := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  simp [q, rate, show p ≠ 2 by omega, decay]
  field_simp

def primeRate (p : ℕ) (t : ℝ) : ℝ := Real.log p / (1 - q p t)

theorem primeRate_bounds (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    Real.log p ≤ primeRate p t ∧ primeRate p t ≤ Real.log p + 0.55 * x t := by
  have hlog := log_prime_ge_one hp2
  have hden := one_sub_q_pos hp ht.le
  have hpos := q_pos hp t
  obtain ⟨hx, hxl⟩ := x_range ht
  unfold primeRate
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith
  have hq : (p : ℝ) * q p t ≤ x t := by
    rw [q_log hp2]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h1 : Real.log p + 0.55 * x t ≤ 0.55 * (p : ℝ) := by
    linarith [log_prime_upper hp2]
  apply (div_le_iff₀ hden).mpr
  linarith [mul_le_mul_of_nonneg_right h1 hpos.le]

private theorem mass_at_prime (hp : p.Prime) (t : ℝ) : mass Z p t = Z t * q p t := by
  rw [mass, score_prime hp, q]

private theorem mass_at_one (t : ℝ) : mass Z 1 t = Z t := by simp [mass]

theorem density_at_prime (hp2 : 2 < p) (ht : 0 < t) :
    (p : ℝ) * density Z 1 p t =
      decay (Real.log p) t * (1 / oddZ t) * (1 - x t / 2) * primeRate p t := by
  have hr : rate p = Real.log p := if_neg (by omega)
  rw [density, mass_at_one, Z_eq ht, ← q_log hp2, hr]
  simp only [Nat.factorization_one, Finsupp.zero_apply, Nat.cast_zero, zero_add, primeRate, x]
  ring

theorem density_from_prime (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    (p : ℝ) * density Z p 2 t = decay (Real.log p) t * (1 / oddZ t) * (x t / 2) := by
  have hne : p ≠ 2 := by omega
  have hval : p.factorization 2 = 0 := by simp [hp.factorization, hne]
  have hden := (one_sub_q_pos Nat.prime_two ht.le).ne'
  rw [density, mass_at_prime hp, hval, show rate 2 = 1 by simp [rate], ← q_log hp2, Z_eq ht]
  rw [← q_two t]
  unfold x
  rw [← q_two t]
  simp only [Nat.cast_zero, zero_add, one_mul]
  field_simp

theorem density_from_two (hp2 : 2 < p) (t : ℝ) :
    density Z 2 p t = density Z 1 p t * (x t / 2) := by
  have hne : 2 ≠ p := by omega
  have hval : Nat.factorization 2 p = 0 := by
    simp [Nat.prime_two.factorization, hne]
  rw [density, density, mass_at_prime Nat.prime_two, mass_at_one, hval, q_two]
  simp only [Nat.factorization_one, Finsupp.zero_apply, Nat.cast_zero, zero_add, x]
  ring

theorem density_difference_bound (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    (p : ℝ) * (density Z 1 p t - density Z p 2 t) ≤
      decay (Real.log p) t * U (x t) *
        ((1 - x t / 2) * (Real.log p + 0.55 * x t) - x t/2) := by
  obtain ⟨hx, hxl⟩ := x_range ht
  have hd : 0 ≤ decay (Real.log p) t := (Real.exp_pos _).le
  have hz := oddZ_pos ht
  have hlog := log_prime_ge_one hp2
  have hb := (primeRate_bounds hp hp2 ht).2
  have hhalf : 0 ≤ 1 - x t / 2 := by linarith
  have hbracket : 0 ≤ (1 - x t / 2) * (Real.log p + 0.55 * x t) - x t/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hhalf]
  calc
    _ = decay (Real.log p) t * (1 / oddZ t) *
        ((1 - x t / 2) * primeRate p t - x t/2) := by
      rw [mul_sub, density_at_prime hp2 ht, density_from_prime hp hp2 ht]
      ring
    _ ≤ decay (Real.log p) t * (1 / oddZ t) *
        ((1 - x t / 2) * (Real.log p + 0.55 * x t) - x t/2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hb hhalf) le_rfl)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_le_U ht) hd) hbracket

theorem density_sum_bound (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t) :
    decay (Real.log p) t * V (x t) * (1 - (x t)^2 / 4) * Real.log p ≤
      (p : ℝ) * (density Z 1 p t + density Z 2 p t) := by
  obtain ⟨hx, hxl⟩ := x_range ht
  have hd : 0 ≤ decay (Real.log p) t := (Real.exp_pos _).le
  have hz := oddZ_pos ht
  have hlog : 0 ≤ Real.log p := zero_le_one.trans (log_prime_ge_one hp2)
  have hb := (primeRate_bounds hp hp2 ht).1
  have hhalf : 0 ≤ 1 - (x t)^2 / 4 := by nlinarith
  calc
    _ ≤ decay (Real.log p) t * (1 / oddZ t) * (1 - (x t)^2 / 4) * Real.log p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (V_le_inv ht) hd) hhalf) hlog
    _ ≤ decay (Real.log p) t * (1 / oddZ t) * (1 - (x t)^2 / 4) * primeRate p t :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [density_from_two hp2, mul_add, ← mul_assoc (p : ℝ), density_at_prime hp2 ht]
      ring

end Farhi.Kernel
end
end PartFarhiPrimeFactors

/-! ## FarhiPrimeLocal -/
section PartFarhiPrimeLocal
/-!
# Local inequalities for the transfer

The signed difference between the desired prime weight and the actual
incoming weight is strictly inside the interval allowed by the two
edges ending at twice that prime.
-/

noncomputable section
namespace Farhi.Kernel
open Transform

private theorem cost_integral {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    Integral (density Z n p) (cost Z n p) :=
  ⟨density_integrable hn hp, rfl⟩

theorem prime_lower (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (p : ℝ) * (r p - E p (2 * p)) ≤ G (Real.log p) := by
  rw [Nat.mul_comm 2 p, E_mul hp.two_le Nat.prime_two]
  have h := ((cost_integral (by decide : 0 < 1) hp).sub
    (cost_integral hp.pos Nat.prime_two)).scale (p : ℝ)
  exact h.le (G_integral (Farhi.log_pos hp.two_le)) (fun _ ht => density_difference_bound hp hp2 ht)

theorem prime_upper (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    P (Real.log p) ≤ (p : ℝ) * (r p + E 2 (2 * p)) := by
  rw [E_mul (le_refl 2) hp]
  have h := ((cost_integral (by decide : 0 < 1) hp).add
    (cost_integral (by decide : 0 < 2) hp)).scale (p : ℝ)
  exact (P_integral (Farhi.log_pos hp.two_le)).le h (fun _ ht => density_sum_bound hp hp2 ht)

theorem lo_strict {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 0.90)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : -E p (2*p) < w t p - r p := by
  have hs := log_prime_ge_one hp2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb' := (prime_lower p hp hp2).trans_lt (forced hs)
  have hw : (p : ℝ) * w 0.90 p = 1 / (Real.log p + 0.90) := by
    unfold w
    field_simp
  rw [← hw] at hb'
  have h := lt_of_mul_lt_mul_left hb' hp'.le
  linarith [w_anti ht hb hp.two_le]

theorem hi_strict {t : ℝ} (ha : 0.78 ≤ t)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : w t p - r p < E 2 (2*p) := by
  have hs := log_prime_ge_one hp2
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb' := (possible hs).trans_le (prime_upper p hp hp2)
  have hw : (p : ℝ) * w 0.78 p = 1 / (Real.log p + 0.78) := by
    unfold w
    field_simp
  rw [← hw] at hb'
  have h := lt_of_mul_lt_mul_left hb' hp'.le
  linarith [w_anti (by norm_num) ha hp.two_le]

theorem lo {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 0.90)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : -E p (2*p) ≤ w t p - r p :=
  (lo_strict ht hb p hp hp2).le

theorem hi {t : ℝ} (ha : 0.78 ≤ t)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : w t p - r p ≤ E 2 (2*p) :=
  (hi_strict ha p hp hp2).le

end Farhi.Kernel
end
end PartFarhiPrimeLocal

/-! ## FarhiConvex -/
section PartFarhiConvex
/-! The extra incoming mass at odd composites. Convexity at a midpoint
suffices after splitting a composite into two nontrivial factors. -/
noncomputable section
namespace Farhi
open Real Set

private def K (x : ℝ) := (x-2) * exp x + x + 2

private theorem K_deriv (x : ℝ) :
    HasDerivAt K ((x-1)*exp x + 1) x := by
  have h := ((((hasDerivAt_id' x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
    (hasDerivAt_id' x)).add_const 2
  convert h using 1
  ring

private theorem K_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ K x := by
  have hm : MonotoneOn K (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (K_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (K_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro y _
    rw [(K_deriv y).deriv]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
    linarith
  have h0 : K 0 = 0 := by norm_num [K]
  exact h0 ▸ hm (self_mem_Ici) hx hx

def phi (x : ℝ) := x / (exp x - 1)
private def phi' (x : ℝ) := (exp x - 1 - x*exp x) / (exp x - 1)^2

private theorem phi_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt phi (phi' x) x := by
  have hne := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  simpa only [phi, phi', one_mul] using
    (hasDerivAt_id' x).div ((Real.hasDerivAt_exp x).sub_const 1) hne

private theorem phi_deriv2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi' (exp x * K x / (exp x - 1)^3) x := by
  have hne := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  have he := (Real.hasDerivAt_exp x).sub_const 1
  have h := (he.sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_exp x))).div
    (he.pow 2) (pow_ne_zero 2 hne)
  convert h using 1
  unfold K
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem phi_convex : ConvexOn ℝ (Ioi 0) phi := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := phi') (f'' := fun x => exp x * K x / (exp x - 1)^3)
    (fun x hx => (phi_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (phi_deriv (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (phi_deriv2 (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (K_nonneg hp.le))
    (pow_nonneg (sub_nonneg.mpr (one_lt_exp_iff.mpr hp).le) _)

theorem phi_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a+b) * exp (-((a+b)/2)) ≤ phi a + phi b := by
  have h := phi_convex.2 (show a ∈ Ioi 0 from ha) (show b ∈ Ioi 0 from hb)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * a + 1 / 2 * b = (a+b)/2 by ring] at h
  have hl : (a+b)/2 * exp (-((a+b)/2)) ≤ phi ((a+b)/2) := by
    rw [exp_neg, ← div_eq_mul_inv, phi]
    exact div_le_div_of_nonneg_left (by positivity)
      (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))) (by linarith)
  linarith

end Farhi
end
end PartFarhiConvex

/-! ## FarhiBonus -/
section PartFarhiBonus
/-! Pointwise lower bounds for the sum of the rate corrections over prime factors. -/
noncomputable section
namespace Farhi.Kernel
open Real Finset Transform

variable {n m p : ℕ} {t : ℝ}

theorem score_formula (hn : n ≠ 0) :
    score n = log n + (n.factorization 2 : ℝ) * (1 - log 2) := by
  have he : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  have hf : ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p = log n := by
    have h := Real.log_prod (s := n.primeFactors)
      (f := fun p => (p : ℝ) ^ n.factorization p) (fun p hp =>
        pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))
    rw [he] at h
    simpa only [Real.log_pow] using h.symm
  rw [← hf, ← sub_eq_iff_eq_add', score, ← sum_sub_distrib]
  by_cases h : 2 ∈ n.primeFactors
  · rw [sum_eq_single_of_mem 2 h]
    · simp [rate, mul_sub]
    · intro p _ hp
      simp [rate, hp]
  · have h2 : n.factorization 2 = 0 := by simpa [← Nat.support_factorization] using h
    rw [h2, Nat.cast_zero, zero_mul]
    exact sum_eq_zero fun p hp => by simp [rate, show p ≠ 2 from fun he => h (he ▸ hp)]

theorem score_ge_one (hn : 2 ≤ n) : 1 ≤ score n := by
  by_cases h : n = 2
  · simp [h, score_prime Nat.prime_two, rate]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
    (show (3 : ℝ) ≤ n by exact_mod_cast (show 3 ≤ n by omega))
  rw [score_formula (by omega : n ≠ 0)]
  exact le_add_of_le_of_nonneg (by linarith [log_three_gt])
    (mul_nonneg (by positivity) (by linarith [Real.log_two_lt_d9]))

theorem split_composite (hn : 2 ≤ n) (hc : ¬n.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ n = a*b := by
  obtain ⟨a, hd, h1, h2⟩ := (Nat.not_prime_iff_exists_dvd_ne hn).mp hc
  obtain ⟨b, rfl⟩ := hd
  have ha : a ≠ 0 := fun h => by simp [h] at hn
  have hb : b ≠ 0 := fun h => by simp [h] at hn
  have hb' : b ≠ 1 := fun h => h2 (by simp [h])
  exact ⟨a, b, by omega, by omega, rfl⟩

theorem score_ge_two (hn : 2 ≤ n) (hc : ¬n.Prime) : 2 ≤ score n := by
  obtain ⟨a,b,ha,hb,rfl⟩ := split_composite hn hc
  rw [score_add (by omega : a ≠ 0) (by omega : b ≠ 0)]
  linarith [score_ge_one ha, score_ge_one hb]

def bonus (n : ℕ) (t : ℝ) :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * rate p * q p t / (1 - q p t)

theorem bonus_on {D : Finset ℕ} (hD : n.primeFactors ⊆ D) :
    bonus n t = ∑ p ∈ D, (n.factorization p : ℝ) * rate p * q p t / (1 - q p t) := by
  apply sum_subset hD
  intro p _ hp
  have he : n.factorization p = 0 := by simpa [← Nat.support_factorization] using hp
  simp [he]

theorem bonus_add (hm : m ≠ 0) (hn : n ≠ 0) :
    bonus (m*n) t = bonus m t + bonus n t := by
  rw [bonus_on (D := m.primeFactors ∪ n.primeFactors) (by rw [Nat.primeFactors_mul hm hn]),
    bonus_on (n := m) (D := m.primeFactors ∪ n.primeFactors) subset_union_left,
    bonus_on (n := n) (D := m.primeFactors ∪ n.primeFactors) subset_union_right]
  simp [Nat.factorization_mul hm hn, add_mul, add_div, sum_add_distrib]

theorem bonus_two (hn : n ≠ 0) (hd : 2 ∣ n) (ht : 0 < t) :
    (n.factorization 2 : ℝ) * (x t / 2) / (1 - x t / 2) ≤ bonus n t := by
  have h₂ := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
  unfold bonus
  have h := single_le_sum (f := fun p => (n.factorization p : ℝ) * rate p * q p t / (1-q p t))
    (s := n.primeFactors) (fun p hp => by
      have hpp := (Nat.mem_primeFactors.mp hp).1
      have hr := rate_pos hpp
      have hq := q_pos hpp t
      have hone := one_sub_q_pos hpp ht.le
      positivity) h₂
  simpa [rate, q_two, x] using h

theorem score_odd (hn : n ≠ 0) (ho : ¬2 ∣ n) : score n = log n := by
  rw [score_formula hn, Nat.factorization_eq_zero_of_not_dvd ho]
  simp

theorem bonus_odd_one (hn : 2 ≤ n) (ho : ¬2 ∣ n) (ht : 0 < t) :
    phi ((1+t)*score n) ≤ (1+t)*bonus n t := by
  have hsn := score_ge_one hn
  have hsn' : 0 < score n := by linarith
  have hen : 1 < exp ((1+t)*score n) := one_lt_exp_iff.mpr (by positivity)
  have hb : score n / (exp ((1+t)*score n) - 1) ≤ bonus n t := by
    conv_lhs => lhs; unfold score
    rw [Finset.sum_div]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hpn, hn'⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by rintro rfl; contradiction
    have hle : rate p ≤ score n := by
      rw [rate, if_neg hne, score_odd hn' ho]
      exact Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) hpn)
    have hr := rate_pos hpp
    have hq : q p t = 1 / exp ((1+t)*rate p) := by
      rw [one_div, ← Real.exp_neg, q, rate, if_neg hne]
      conv_lhs => rhs; rw [← Real.exp_log (by exact_mod_cast hpp.pos : (0:ℝ) < p)]
      rw [← Real.exp_sub]
      congr 1
      ring
    have hex : 1 < exp ((1+t)*rate p) := one_lt_exp_iff.mpr (by positivity)
    have he := sub_pos.mpr hex
    have he' := one_sub_q_pos hpp ht.le
    calc
      _ ≤ (n.factorization p : ℝ) * rate p / (exp ((1+t)*rate p) - 1) := by
        gcongr
      _ = _ := by
        rw [hq] at he' ⊢
        field_simp

  unfold phi
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem bonus_odd (hn : 2 ≤ n) (hc : ¬n.Prime) (ho : ¬2 ∣ n) (ht : 0 < t) :
    score n * exp (-(1+t)*(score n/2)) ≤ bonus n t := by
  obtain ⟨a,b,ha,hb,rfl⟩ := split_composite hn hc
  have ha' : ¬2 ∣ a := fun h => ho (dvd_mul_of_dvd_left h _)
  have hb' : ¬2 ∣ b := fun h => ho (dvd_mul_of_dvd_right h _)
  have h1 := bonus_odd_one ha ha' ht
  have h2 := bonus_odd_one hb hb' ht
  have hp := phi_pair (show 0 < (1+t)*score a from
    mul_pos (by positivity) (by linarith [score_ge_one ha]))
    (show 0 < (1+t)*score b from mul_pos (by positivity) (by linarith [score_ge_one hb]))
  have he := hp.trans (add_le_add h1 h2)
  rw [← mul_add, ← mul_add] at he
  rw [score_add (by omega : a ≠ 0) (by omega : b ≠ 0), bonus_add (by omega : a ≠ 0) (by omega : b ≠ 0)]
  rw [mul_assoc, show -((1+t)*(score a + score b)/2) = -(1+t)*((score a+score b)/2) by ring] at he
  exact le_of_mul_le_mul_left he (by positivity)

end Farhi.Kernel
end
end PartFarhiBonus

/-! ## FarhiComposite -/
section PartFarhiComposite
/-! The composite inequality. We compare the incoming integrated flow
with explicit functions before integrating. All shifts are real. -/
noncomputable section
namespace Farhi.Kernel
open Finset MeasureTheory Transform

variable {n p : ℕ} {t : ℝ}

def arrivals (n : ℕ) (t : ℝ) :=
  ∑ p ∈ n.primeFactors, density Z (n/p) p t

theorem arrivals_integral (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    Integral (arrivals n) (incoming E n) := by
  have hi : ∀ p ∈ n.primeFactors, IntegrableOn (density Z (n/p) p) (Set.Ioi 0) := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact density_integrable (cofactor (by omega : 0 < n) hd).1 hpp
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  unfold arrivals
  rw [integral_finset_sum _ hi, incoming_eq hn hc]
  rfl

theorem arrivals_eq (hn : 0 < n) (ht : 0 < t) :
    (n : ℝ) * arrivals n t =
    decay (score n) t * (1 / oddZ t) * ((1-x t/2) * (score n + bonus n t)) := by
  have h : arrivals n t = mass Z n t * (score n + bonus n t) := by
    unfold arrivals score bonus
    rw [← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have he := unit_balance Z hn hpp ht.le
    rw [if_pos hp] at he
    unfold density at he
    unfold density
    linear_combination -he
  rw [h]
  unfold mass decay x
  rw [Z_eq ht]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

private theorem fx_pos (ht : 0 < t) : 0 < 1 - x t / 2 := by
  have h := one_sub_q_pos Nat.prime_two ht.le
  rw [q_two] at h
  exact h

theorem even_arrivals (hn : 0 < n) (hd : 2 ∣ n) (ht : 0 < t) :
    decay (score n) t * V (x t) *
      ((1 - x t/2)*score n + (n.factorization 2 : ℝ) * x t/2) ≤ (n : ℝ) * arrivals n t := by
  rw [arrivals_eq hn ht]
  have hdcy : 0 < decay (score n) t := Real.exp_pos _
  have hx : 0 < x t := Real.exp_pos _
  have hf := fx_pos ht
  have hz := oddZ_pos ht
  have hs := score_nonneg n
  have hb := (div_le_iff₀ hf).mp (bonus_two hn.ne' hd ht)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (V_le_inv ht) hdcy.le)
    (by linarith only [hb]) (by positivity) (by positivity)

theorem odd_arrivals (hn : 2 ≤ n) (hc : ¬ n.Prime) (ho : ¬ 2 ∣ n) (ht : 0 < t) :
    decay (score n) t * V (x t) * (1 - x t / 2) *
      (score n + score n * Real.exp (-(1+t)*(score n/2))) ≤ (n : ℝ) * arrivals n t := by
  rw [arrivals_eq (by omega : 0 < n) ht, mul_assoc _ (1 - x t / 2)]
  have hdcy : 0 < decay (score n) t := Real.exp_pos _
  have hf := fx_pos ht
  have hz := oddZ_pos ht
  have hs := score_nonneg n
  exact mul_le_mul (mul_le_mul_of_nonneg_left (V_le_inv ht) hdcy.le)
    (mul_le_mul_of_nonneg_left (add_le_add_right (bonus_odd hn hc ho ht) _) hf.le)
    (by positivity) (by positivity)

/-- The composite estimate holds at 0.78, strictly below the crossing. -/
theorem composite (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    w 0.78 n < incoming E n := by
  have hs := score_ge_two hn hc
  have hs' : 0 < score n := by linarith
  have hn' : 0 < n := by omega
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  have hi := (arrivals_integral hn hc).scale (n : ℝ)
  have he : (n : ℝ) * w 0.78 n = 1 / (Real.log n + 0.78) := by
    unfold w
    field_simp
  apply lt_of_mul_lt_mul_left _ hn''.le
  rw [he]
  by_cases hd : 2 ∣ n
  · have hr : (1:ℝ) ≤ n.factorization 2 := by
      exact_mod_cast Nat.prime_two.factorization_pos_of_dvd hn'.ne' hd
    have hrs : (n.factorization 2 : ℝ) ≤ score n := by
      have h₂ := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn'.ne'⟩
      have h := single_le_sum (f := fun p => (n.factorization p : ℝ) * rate p)
        (s := n.primeFactors) (fun p hp => mul_nonneg (by positivity)
          (rate_pos (Nat.mem_primeFactors.mp hp).1).le) h₂
      simpa [score, rate] using h
    have hden : score n - 0.31 * (n.factorization 2 : ℝ) + 0.78 ≤ Real.log n + 0.78 := by
      rw [score_formula hn'.ne']
      nlinarith only [mul_nonneg (show 0 ≤ (n.factorization 2 : ℝ) by positivity)
        (show 0 ≤ Real.log 2 - 0.69 by linarith [Real.log_two_gt_d9])]
    exact (one_div_le_one_div_of_le (by linarith) hden).trans_lt
      ((Transform.even hs hr hrs).trans_le
        ((even_integral hs' _).le hi (fun _ ht => even_arrivals hn' hd ht)))
  · rw [← score_odd hn'.ne' hd]
    exact (Transform.odd hs).trans_le
      ((odd_integral hs').le hi (fun _ ht => odd_arrivals hn hc hd ht))

end Farhi.Kernel
end
end PartFarhiComposite

/-! ## FarhiCancellation -/
section PartFarhiCancellation
/-! A weighted cut inequality. Only finitely many vertices and edges are used.
There is no probability space or assumption of summability of the edge array. -/
noncomputable section
open Finset
namespace Farhi

/-- All divisors ≥ 2 of a finite set. -/
def down (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun a => (Icc 2 a).filter fun d => d ∣ a

theorem mem_down {A : Finset ℕ} {n : ℕ} : n ∈ down A ↔
    2 ≤ n ∧ ∃ a ∈ A, n ≤ a ∧ n ∣ a := by
  simp only [down, mem_biUnion, mem_filter, mem_Icc]
  constructor
  · rintro ⟨a, ha, ⟨hn, hna⟩, hd⟩
    exact ⟨hn, a, ha, hna, hd⟩
  · rintro ⟨hn, a, ha, hna, hd⟩
    exact ⟨a, ha, ⟨hn, hna⟩, hd⟩

def capacity (e : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n.Prime then r n else incoming e n

namespace Flow
variable {e : ℕ → ℕ → ℝ} {r : ℕ → ℝ}

theorem out_le (hf : Flow e r) {m : ℕ} (hm : 2 ≤ m) (S : Finset ℕ) :
    ∑ n ∈ S, e m n ≤ capacity e r m := by
  unfold capacity
  split
  · exact hf.prime m ‹_› S
  · exact hf.comp m hm ‹_› S

/-- Every predecessor of a divisor belongs to the same finite closure
and cannot belong to the primitive set. -/
theorem predecessor (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {m n : ℕ} (hn : n ∈ down A) (he : e m n ≠ 0) : m ∈ down A \ A := by
  obtain ⟨hm, hd, hmn⟩ := hf.support m n he
  obtain ⟨_, a, ha', hna, hd'⟩ := mem_down.mp hn
  have hma := hd.trans hd'
  exact mem_sdiff.mpr ⟨mem_down.mpr ⟨hm, a, ha', hmn.le.trans hna, hma⟩,
    fun h => (hmn.trans_le hna).ne (ha.2 m h a ha' hma)⟩

theorem incoming_le (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {n : ℕ} (hn : n ∈ down A) :
    incoming e n ≤ ∑ m ∈ down A \ A, e m n := by
  let S := (Icc 2 n).filter fun m => e m n ≠ 0
  have hs : S ⊆ down A \ A := fun _ hm => hf.predecessor ha hn (mem_filter.mp hm).2
  have heq : ∑ m ∈ S, e m n = incoming e n := by
    apply sum_subset (filter_subset _ _)
    exact fun m hm h => by_contra fun hne => h (mem_filter.mpr ⟨hm, hne⟩)
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => hf.nonneg m n)

/-- The weighted mass of an antichain is at most the cost of its prime divisors. -/
theorem edge_cut (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {R : ℕ → ℝ} (hR : ∀ n, 2 ≤ n → 0 ≤ R n)
    (hanti : ∀ m n, e m n ≠ 0 → R n ≤ R m) :
    ∑ n ∈ A, R n * capacity e r n ≤
      ∑ p ∈ (down A).filter Nat.Prime, R p * r p := by
  let D := down A
  have hsub : A ⊆ D := fun n hn => mem_down.mpr ⟨ha.1 n hn, n, hn, le_rfl, dvd_rfl⟩
  have hcol : ∀ n ∈ D, R n * capacity e r n ≤
      (if n.Prime then R n * r n else 0) + ∑ m ∈ D \ A, R m * e m n := by
    intro n hn
    by_cases hp : n.Prime
    · simp only [capacity, if_pos hp, le_add_iff_nonneg_right]
      exact sum_nonneg fun m hm => mul_nonneg
        (hR _ (mem_down.mp (mem_sdiff.mp hm).1).1) (hf.nonneg m n)
    · simp only [capacity, if_neg hp, zero_add]
      refine (mul_le_mul_of_nonneg_left (hf.incoming_le ha hn)
        (hR n (mem_down.mp hn).1)).trans ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun m _ => ?_
      by_cases he : e m n = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right (hanti m n he) (hf.nonneg m n)
  have hrow : ∑ m ∈ D \ A, ∑ n ∈ D, R m * e m n ≤
      ∑ m ∈ D \ A, R m * capacity e r m := by
    refine sum_le_sum fun m hm => ?_
    have hm2 := (mem_down.mp (mem_sdiff.mp hm).1).1
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.out_le hm2 D) (hR m hm2)
  have h := sum_le_sum hcol
  rw [sum_add_distrib, ← sum_filter, sum_comm (s := D) (t := D \ A),
    ← sum_sdiff hsub] at h
  exact le_of_add_le_add_left (h.trans ((add_le_add_right hrow _).trans_eq (add_comm _ _)))

theorem cut (hf : Flow e r) {A : Finset ℕ} (ha : Primitive (A : Set ℕ))
    {R : ℕ → ℝ} (hR : ∀ n, 2 ≤ n → 0 ≤ R n)
    (hanti : ∀ m n, 2 ≤ m → m ≤ n → R n ≤ R m) :
    ∑ n ∈ A, R n * capacity e r n ≤
      ∑ p ∈ (down A).filter Nat.Prime, R p * r p := by
  exact hf.edge_cut ha hR (fun m n he =>
    hanti m n (hf.support m n he).1 (hf.support m n he).2.2.le)

end Flow
end Farhi
end
end PartFarhiCancellation

/-! ## FarhiTransfer -/
section PartFarhiTransfer
/-!
# Redistribution between the edges ending at twice an odd prime

At each vertex `2 * p`, move a signed amount from the edge out of `2` to
the edge out of `p`. The incoming sum stays fixed. For the outgoing sum at
`2`, exhaust the prime set by finite sets containing the prime halves of
the destinations under consideration. This avoids summing a signed series.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi
namespace Transfer

variable {e : ℕ → ℕ → ℝ} {r W : ℕ → ℝ}

/-- The signed transfer at vertex `n`. -/
def delta (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 2 * (n / 2) ∧ (n / 2).Prime ∧ 2 < n / 2 then d (n / 2) else 0

/-- At `2 * p`, debit source `2` and credit source `p`. -/
def move (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (m n : ℕ) : ℝ :=
  e m n + ((if m = n / 2 then delta d n else 0) - (if m = 2 then delta d n else 0))

theorem delta_eq (d : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    delta d (2 * p) = d p := by
  have h : 2 * p / 2 = p := by omega
  simp [delta, h, hp, hp2]

theorem delta_ne {d : ℕ → ℝ} {n : ℕ} (h : delta d n ≠ 0) :
    n = 2 * (n / 2) ∧ (n / 2).Prime ∧ 2 < n / 2 := by
  by_contra hn
  exact h (if_neg hn)

theorem move_incoming (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (n : ℕ) :
    incoming (move e d) n = incoming e n := by
  by_cases h : delta d n = 0
  · simp [incoming, move, h]
  obtain ⟨_, _, hp2⟩ := delta_ne h
  have h1 : n / 2 ∈ Icc 2 n := mem_Icc.mpr (by omega)
  have h2 : 2 ∈ Icc 2 n := mem_Icc.mpr (by omega)
  unfold incoming move
  rw [sum_add_distrib, sum_sub_distrib]
  simp [h1, h2]

theorem move_two (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (n : ℕ) :
    move e d 2 n = e 2 n - delta d n := by
  by_cases hn : 2 = n / 2
  · have h : delta d n = 0 := by
      by_contra h'
      have := (delta_ne h').2.2
      omega
    simp [move, h]
  simp [move, hn, sub_eq_add_neg]

theorem move_odd (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (n : ℕ) :
    move e d p n = e p n + (if n = 2 * p then d p else 0) := by
  have hpne : p ≠ 2 := by omega
  by_cases hn : n = 2 * p
  · subst n
    have h : 2 * p / 2 = p := by omega
    simp [move, delta_eq d hp hp2, h, hpne]
  by_cases he : p = n / 2
  · have h : delta d n = 0 := by
      by_contra h'
      exact hn (by rw [he]; exact (delta_ne h').1)
    simp [move, hn, h]
  simp [move, he, hn, hpne]

theorem move_comp (e : ℕ → ℕ → ℝ) (d : ℕ → ℝ) {m : ℕ} (hm : ¬m.Prime)
    (n : ℕ) : move e d m n = e m n := by
  have hmne : m ≠ 2 := by
    rintro rfl
    exact hm Nat.prime_two
  by_cases he : m = n / 2
  · have h : delta d n = 0 := by
      by_contra h'
      exact hm (he.symm ▸ (delta_ne h').2.1)
    simp [move, h]
  simp [move, he, hmne]

theorem move_support (flow : Flow e r) (d : ℕ → ℝ) (m n : ℕ)
    (h : move e d m n ≠ 0) : 2 ≤ m ∧ m ∣ n ∧ m < n := by
  by_cases he : e m n = 0
  · by_cases hd : delta d n = 0
    · exact (h (by simp [move, he, hd])).elim
    obtain ⟨hn, _, hp⟩ := delta_ne hd
    by_cases hm : m = n / 2
    · exact ⟨by omega, ⟨2, by rw [hm, mul_comm]; exact hn⟩, by omega⟩
    by_cases h2 : m = 2
    · exact ⟨by omega, ⟨n / 2, by rw [h2]; exact hn⟩, by omega⟩
    exact (h (by simp [move, he, hm, h2])).elim
  exact flow.support m n he

theorem move_nonneg (flow : Flow e r) {d : ℕ → ℝ}
    (lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2 * p) ≤ d p)
    (hi : ∀ p : ℕ, p.Prime → 2 < p → d p ≤ e 2 (2 * p))
    (m n : ℕ) : 0 ≤ move e d m n := by
  by_cases hd : delta d n = 0
  · simpa [move, hd] using flow.nonneg m n
  obtain ⟨hn, hp, hp2⟩ := delta_ne hd
  by_cases hm : m = n / 2
  · have hm' : m.Prime := hm.symm ▸ hp
    have hm2 : 2 < m := by omega
    have he : n = 2 * m := by omega
    rw [he, move_odd e d hm' hm2, if_pos rfl]
    linarith [lo m hm' hm2]
  by_cases h2 : m = 2
  · rw [h2, move_two, hn, delta_eq d hp hp2]
    exact sub_nonneg.mpr (hi _ hp hp2)
  simpa [move, hm, h2] using flow.nonneg m n

theorem move_odd_bound (flow : Flow e r) {d : ℕ → ℝ}
    (hn : ∀ m n, 0 ≤ move e d m n) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (S : Finset ℕ) :
    ∑ n ∈ S, move e d p n ≤ r p + d p := by
  calc
    _ ≤ ∑ n ∈ insert (2 * p) S, move e d p n :=
      sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun n _ _ => hn _ n)
    _ = (∑ n ∈ insert (2 * p) S, e p n) + d p := by
      simp_rw [move_odd e d hp hp2]
      rw [sum_add_distrib]
      simp
    _ ≤ _ := add_le_add_left (flow.prime p hp _) _

/-- The primes that must be included when estimating the row from `2`. -/
def needed (S : Finset ℕ) : Finset ℕ :=
  insert 2 ((S.image (fun n => n / 2)).filter Nat.Prime)

theorem needed_prime (S : Finset ℕ) : ∀ p ∈ needed S, Nat.Prime p := by
  intro p hp
  rcases mem_insert.mp hp with rfl | h
  · exact Nat.prime_two
  exact (mem_filter.mp h).2

theorem sum_delta (d : ℕ → ℝ) {S Q : Finset ℕ}
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs : needed S ⊆ Q) :
    ∑ n ∈ S ∪ (Q.erase 2).image (fun p => 2 * p), delta d n =
      ∑ p ∈ Q.erase 2, d p := by
  calc
    _ = ∑ n ∈ (Q.erase 2).image (fun p => 2 * p), delta d n := by
      symm
      apply sum_subset subset_union_right
      intro n hn hno
      have hns := (mem_union.mp hn).resolve_right hno
      by_contra h
      obtain ⟨he, hp, h2⟩ := delta_ne h
      have hq' : n / 2 ∈ Q :=
        hs (mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨n, hns, rfl⟩, hp⟩))
      exact hno (mem_image.mpr ⟨n / 2, mem_erase.mpr ⟨by omega, hq'⟩, he.symm⟩)
    _ = _ := by
      rw [sum_image (by intro a _ b _ h; change 2 * a = 2 * b at h; omega)]
      refine sum_congr rfl ?_
      intro p hp
      obtain ⟨hpne, hpq⟩ := mem_erase.mp hp
      have hp' := hq p hpq
      have := hp'.two_le
      exact delta_eq d hp' (by omega)

/-- Finite estimate with the mass at all other primes in `Q` charged first. -/
theorem move_two_finite (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hn : ∀ m n, 0 ≤ move e (fun p => W p - r p) m n) {S Q : Finset ℕ}
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs : needed S ⊆ Q) :
    ∑ n ∈ S, move e (fun p => W p - r p) 2 n ≤ 1 - ∑ p ∈ Q.erase 2, W p := by
  let T := S ∪ (Q.erase 2).image (fun p => 2 * p)
  have htwo : 2 ∈ Q := hs (mem_insert_self _ _)
  have hs' : S ⊆ T := subset_union_left
  calc
    _ ≤ ∑ n ∈ T, move e (fun p => W p - r p) 2 n :=
      sum_le_sum_of_subset_of_nonneg hs' (fun n _ _ => hn _ n)
    _ = (∑ n ∈ T, e 2 n) - ∑ p ∈ Q.erase 2, (W p - r p) := by
      simp_rw [move_two]
      rw [sum_sub_distrib, sum_delta _ hq hs]
    _ ≤ _ := by
      rw [sum_sub_distrib]
      have htotal := hr Q hq
      rw [← sum_erase_add _ _ htwo] at htotal
      linarith [flow.prime 2 Nat.prime_two T]

theorem move_two_bound (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hw : HasSum (fun p : primes => W p.val) 1)
    (hn : ∀ m n, 0 ≤ move e (fun p => W p - r p) m n) (S : Finset ℕ) :
    ∑ n ∈ S, move e (fun p => W p - r p) 2 n ≤ W 2 := by
  let U : Finset primes := (needed S).attach.image
    (fun p => ⟨p.val, needed_prime S p.val p.property⟩)
  have hb : 1 ≤ 1 + W 2 - ∑ n ∈ S, move e (fun p => W p - r p) 2 n := by
    have hlim : Tendsto (fun P : Finset primes => ∑ p ∈ P, W p.val) atTop (𝓝 1) := hw
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop U] with P hP
    let Q := P.image (fun p => p.val)
    have hq : ∀ p ∈ Q, Nat.Prime p := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact q.property
    have hs : needed S ⊆ Q := by
      intro p hp
      refine mem_image.mpr ⟨⟨p, needed_prime S p hp⟩, hP ?_, rfl⟩
      exact mem_image.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩
    have heq : (∑ p ∈ P, W p.val) = ∑ p ∈ Q, W p := by
      unfold Q
      rw [sum_image (by intro a _ b _ h; exact Subtype.ext h)]
    have htwo : 2 ∈ Q := hs (mem_insert_self _ _)
    rw [heq, ← sum_erase_add _ _ htwo]
    linarith [move_two_finite flow hr hn hq hs]
  linarith

end Transfer

/-- Redistribute at twice each odd prime. The row bounds at primes now use
`W`. Every incoming weight at a composite is preserved exactly. -/
theorem flow_move {e : ℕ → ℕ → ℝ} {r W : ℕ → ℝ} (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hw : HasSum (fun p : primes => W p.val) 1)
    (lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2 * p) ≤ W p - r p)
    (hi : ∀ p : ℕ, p.Prime → 2 < p → W p - r p ≤ e 2 (2 * p)) :
    Flow (Transfer.move e (fun p => W p - r p)) W := by
  let d := fun p => W p - r p
  change Flow (Transfer.move e d) W
  have hn : ∀ m n, 0 ≤ Transfer.move e d m n := Transfer.move_nonneg flow lo hi
  refine ⟨hn, Transfer.move_support flow d, ?_, ?_⟩
  · intro p hp S
    by_cases hp2 : p = 2
    · subst p
      exact Transfer.move_two_bound flow hr hw hn S
    have := hp.two_le
    have hb := Transfer.move_odd_bound flow hn hp (by omega) S
    unfold d at hb ⊢
    linarith
  · intro m _ hm S
    rw [Transfer.move_incoming]
    simp_rw [Transfer.move_comp e d hm]
    exact flow.comp m (by assumption) hm S

theorem transfer {e : ℕ → ℕ → ℝ} {r W : ℕ → ℝ} (flow : Flow e r)
    (hr : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∑ p ∈ Q, r p ≤ 1)
    (hw : HasSum (fun p : primes => W p.val) 1)
    (lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2 * p) ≤ W p - r p)
    (hi : ∀ p : ℕ, p.Prime → 2 < p → W p - r p ≤ e 2 (2 * p)) :
    ∃ f, Flow f W ∧ ∀ n, incoming f n = incoming e n := by
  exact ⟨_, flow_move flow hr hw lo hi, Transfer.move_incoming _ _⟩

end Farhi
end
end PartFarhiTransfer

/-! ## FarhiInterval -/
section PartFarhiInterval
/-!
# The shifts for which a primitive set beats the primes

The proof uses finite maximizers. If a finite primitive set maximizes weight
inside a finite universe, we can replace any of its upper tails by the primes
in that tail. This gives the tail inequalities needed to increase the shift.
The argument does not use an estimate for the location of the transition.
-/

noncomputable section
open Finset Filter Topology

namespace Farhi

/-- Some primitive set has strictly larger translated sum than the primes. -/
def BeatsPrimes (h : ℝ) : Prop :=
  ∃ A : Set ℕ, Primitive A ∧ piSum h < F h A

namespace Interval

/-- The weighted gap between two finite sets can only increase, relative to
the initial multiplier, if all tails of the first dominate those of the second. -/
theorem weighted_gap (A P : Finset ℕ) (f r : ℕ → ℝ)
    (hA : ∀ n ∈ A, 2 ≤ n) (hP : ∀ n ∈ P, 2 ≤ n)
    (hr : ∀ k, 2 ≤ k → r k ≤ r (k + 1))
    (ht : ∀ k : ℕ, (∑ n ∈ P with k < n, f n) ≤ ∑ n ∈ A with k < n, f n) :
    r 2 * ((∑ n ∈ A, f n) - ∑ n ∈ P, f n) ≤
      (∑ n ∈ A, r n * f n) - ∑ n ∈ P, r n * f n := by
  let G (k : ℕ) (S : Finset ℕ) := ∑ n ∈ S, r (min k n) * f n
  have base (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n) :
      G 2 S = r 2 * ∑ n ∈ S, f n := by
    unfold G
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => by rw [min_eq_left (hS n hn)]
  have step (k : ℕ) (S : Finset ℕ) :
      G (k + 1) S = G k S + (r (k + 1) - r k) * ∑ n ∈ S with k < n, f n := by
    unfold G
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : k < n
    · rw [if_pos hn, min_eq_left (Nat.succ_le_of_lt hn), min_eq_left hn.le]
      ring
    · rw [if_neg hn, min_eq_right (show n ≤ k + 1 by omega), min_eq_right (le_of_not_gt hn)]
      ring
  have bound (k : ℕ) (hk : 2 ≤ k) :
      r 2 * ((∑ n ∈ A, f n) - ∑ n ∈ P, f n) ≤ G k A - G k P := by
    induction k, hk using Nat.le_induction with
    | base => rw [base A hA, base P hP, mul_sub]
    | succ k hk ih =>
      rw [step, step]
      have hadd := mul_le_mul_of_nonneg_left (ht k) (sub_nonneg.mpr (hr k hk))
      linarith only [ih, hadd]
  let N := max 2 ((A ∪ P).sup id)
  have finalSum (S : Finset ℕ) (hS : S ⊆ A ∪ P) :
      G N S = ∑ n ∈ S, r n * f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ N := le_trans (Finset.le_sup (f := id) (hS hn)) (le_max_right _ _)
    rw [min_eq_right hnN]
  have hb := bound N (le_max_left _ _)
  rwa [finalSum A Finset.subset_union_left, finalSum P Finset.subset_union_right] at hb

private theorem mixed_primitive {A P : Finset ℕ} (hA : Primitive ↑A)
    (hP : ∀ p ∈ P, Nat.Prime p) (k : ℕ) :
    Primitive (↑((A.filter fun n => n ≤ k) ∪ (P.filter fun p => k < p)) : Set ℕ) := by
  constructor
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter] at hn
    exact hn.elim (fun h => hA.1 n h.1) (fun h => (hP n h.1).two_le)
  intro m hm n hn hd
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter] at hm hn
  rcases hn with ⟨hn, hnk⟩ | ⟨hn, _⟩
  · rcases hm with ⟨hm, _⟩ | ⟨_, hmk⟩
    · exact hA.2 m hm n hn hd
    · have hn2 := hA.1 n hn
      have hmn := Nat.le_of_dvd (by omega : 0 < n) hd
      omega
  · have hm2 : 2 ≤ m := hm.elim (fun h => hA.1 m h.1) (fun h => (hP m h.1).two_le)
    exact ((Nat.Prime.dvd_iff_eq (hP n hn) (show m ≠ 1 by omega)).mp hd).symm

/-- Optimize over subsets of the union of the challenger and a finite prime sample.
The resulting primitive set dominates the sample in every upper tail. -/
theorem find_dominating {A P : Finset ℕ} (hA : Primitive ↑A)
    (hP : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℝ) :
    ∃ B : Finset ℕ, Primitive ↑B ∧ (∑ n ∈ A, f n) ≤ (∑ n ∈ B, f n) ∧
      ∀ k : ℕ, (∑ p ∈ P with k < p, f p) ≤ ∑ n ∈ B with k < n, f n := by
  classical
  let C := (A ∪ P).powerset.filter fun S : Finset ℕ => Primitive ↑S
  have hAC : A ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, hA⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C (fun S => ∑ n ∈ S, f n) ⟨A, hAC⟩
  obtain ⟨hBsub, hBprim⟩ := Finset.mem_filter.mp hB
  refine ⟨B, hBprim, hmax A hAC, fun k => ?_⟩
  let L := B.filter fun n => n ≤ k
  let H := P.filter fun p => k < p
  have hLC : L ∪ H ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, mixed_primitive hBprim hP k⟩
    exact Finset.union_subset
      (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.mem_powerset.mp hBsub))
      (Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_right)
  have hd : Disjoint L H := by
    refine Finset.disjoint_left.mpr fun n hn hn' => ?_
    exact (not_lt_of_ge (Finset.mem_filter.mp hn).2) (Finset.mem_filter.mp hn').2
  have hmax' : (∑ n ∈ L ∪ H, f n) ≤ ∑ n ∈ B, f n := hmax _ hLC
  rw [Finset.sum_union hd] at hmax'
  have hpart := Finset.sum_filter_add_sum_filter_not B (fun n => k < n) f
  simp only [not_lt] at hpart
  change (∑ p ∈ H, f p) ≤ _
  change _ + (∑ n ∈ L, f n) = _ at hpart
  linarith only [hmax', hpart]

def ratio (h u : ℝ) (n : ℕ) :=
  (Real.log (n : ℝ) + h) / (Real.log (n : ℝ) + u)

private theorem ratio_pos {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    0 < ratio h u 2 :=
  div_pos (add_pos_of_pos_of_nonneg (log_pos (le_refl 2)) hh)
    (add_pos_of_pos_of_nonneg (log_pos (le_refl 2)) hu)

private theorem ratio_step {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u) (k : ℕ) (hk : 2 ≤ k) :
    ratio h u k ≤ ratio h u (k + 1) := by
  have hk' := log_pos hk
  have hk1 := log_pos (show 2 ≤ k + 1 by omega)
  have hu' := hh.trans hu
  have hl : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast Nat.le_succ k)
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

private theorem ratio_mul {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u)
    {n : ℕ} (hn : 2 ≤ n) : ratio h u n * w h n = w u n := by
  have hn' : 0 < n := by omega
  have hl := log_pos hn
  unfold ratio w
  field_simp

/-- Finite comparison with a uniform lower bound for the new gap. -/
theorem shift_gap {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u)
    {A P : Finset ℕ} (hA : Primitive ↑A) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∃ B : Finset ℕ, Primitive ↑B ∧
      ratio h u 2 * ((∑ n ∈ A, w h n) - ∑ p ∈ P, w h p) ≤
        (∑ n ∈ B, w u n) - ∑ p ∈ P, w u p := by
  obtain ⟨B, hB, hmax, htail⟩ := find_dominating hA hP (w h)
  have hu' := hh.trans hu
  have hp2 : ∀ p ∈ P, 2 ≤ p := fun p hp => (hP p hp).two_le
  have hgap := weighted_gap B P (w h) (ratio h u) hB.1 hp2 (ratio_step hh hu) htail
  have heq (S : Finset ℕ) (hs : ∀ n ∈ S, 2 ≤ n) :
      (∑ n ∈ S, ratio h u n * w h n) = ∑ n ∈ S, w u n :=
    Finset.sum_congr rfl fun n hn => ratio_mul hh hu' (hs n hn)
  rw [heq B hB.1, heq P hp2] at hgap
  exact ⟨B, hB, le_trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hmax le_rfl) (ratio_pos hh hu').le) hgap⟩

private theorem finite_sum (h : ℝ) (A : Finset ℕ) :
    F h (A : Set ℕ) = ∑ n ∈ A, w h n := by
  unfold F
  rw [tsum_fintype]
  exact Finset.sum_finset_coe (w h) A

/-- A strict gain always has a finite witness, even though the definition
allows arbitrary primitive sets. A positive real `tsum` forces convergence. -/
theorem finite_witness {h : ℝ} (hh : 0 ≤ h) :
    BeatsPrimes h ↔ ∃ A : Finset ℕ, Primitive ↑A ∧ piSum h < ∑ n ∈ A, w h n := by
  constructor
  · rintro ⟨A, hA, ha⟩
    have hpi : 0 ≤ piSum h :=
      tsum_nonneg fun p : primes => (w_pos hh (primes_primitive.1 p p.property)).le
    have hs : Summable (fun n : A => w h n.val) := by
      by_contra hn
      have hzero : F h A = 0 := tsum_eq_zero_of_not_summable hn
      exact (not_lt_of_ge hpi) (ha.trans_eq hzero)
    have ht : Tendsto (fun S : Finset A => ∑ n ∈ S, w h n.val) atTop (𝓝 (F h A)) :=
      hs.hasSum
    obtain ⟨S, hS⟩ := (ht.eventually (lt_mem_nhds ha)).exists
    let e : A ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : ∀ n ∈ S.map e, n ∈ A := by
      intro n hn
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hn
      exact a.property
    refine ⟨S.map e, ⟨fun n hn => hA.1 n (hsub n hn),
      fun m hm n hn => hA.2 m (hsub m hm) n (hsub n hn)⟩, ?_⟩
    rw [Finset.sum_map]
    exact hS
  · rintro ⟨A, hA, ha⟩
    exact ⟨↑A, hA, by rwa [finite_sum]⟩

/-- Relative openness follows from one finite witness and continuity on
the nonnegative half-line. -/
theorem open_of_continuous (hc : ContinuousOn piSum (Set.Ici 0)) :
    IsOpen {h : Set.Ici (0 : ℝ) | BeatsPrimes h.val} := by
  refine isOpen_iff_mem_nhds.mpr fun h hh => ?_
  obtain ⟨A, hA, ha⟩ := (finite_witness h.property).mp hh
  have hc₁ : Continuous (fun u : Set.Ici (0 : ℝ) => piSum u.val) :=
    continuousOn_iff_continuous_restrict.mp hc
  have hc₂ : Continuous (fun u : Set.Ici (0 : ℝ) => ∑ n ∈ A, w u.val n) := by
    refine continuous_finset_sum _ fun n hn => ?_
    have hn2 := hA.1 n hn
    have hn' : 0 < n := by omega
    have hl := log_pos hn2
    unfold w
    refine continuous_const.div (continuous_const.mul (continuous_const.add continuous_subtype_val)) ?_
    intro u
    have hu : 0 ≤ u.val := u.property
    positivity
  refine Filter.mem_of_superset ((isOpen_lt hc₁ hc₂).mem_nhds (x := h) ha) fun u hu => ?_
  exact (finite_witness u.property).mpr ⟨A, hA, hu⟩

/-- Take a finite prime sample accurate at the new shift. At the old shift
its sum is bounded by the full prime sum, so the old gap suffices. -/
theorem upward_of_summable {h u : ℝ} (hh : 0 ≤ h) (hu : h ≤ u)
    (hs : Summable (fun p : primes => w h p.val))
    (hs' : Summable (fun p : primes => w u p.val)) (hw : BeatsPrimes h) :
    BeatsPrimes u := by
  have hu' := hh.trans hu
  obtain ⟨A, hA, ha⟩ := (finite_witness hh).mp hw
  have hr := ratio_pos hh hu'
  have hgap := mul_pos hr (sub_pos.mpr ha)
  have ht : Tendsto (fun S : Finset primes => ∑ p ∈ S, w u p.val) atTop (𝓝 (piSum u)) :=
    hs'.hasSum
  obtain ⟨S, hS⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self (piSum u) hgap))).exists
  let e : primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let P := S.map e
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    exact a.property
  have hP₁ : (∑ p ∈ P, w h p) ≤ piSum h := by
    unfold P
    rw [Finset.sum_map]
    exact hs.sum_le_tsum S fun p _ => (w_pos hh (primes_primitive.1 p p.property)).le
  have hP₂ : piSum u - ratio h u 2 * ((∑ n ∈ A, w h n) - piSum h) < ∑ p ∈ P, w u p := by
    unfold P
    rw [Finset.sum_map]
    exact hS
  obtain ⟨B, hB, hb⟩ := shift_gap hh hu hA hP
  refine (finite_witness hu').mpr ⟨B, hB, ?_⟩
  linarith only [hP₂, hb, mul_le_mul_of_nonneg_left hP₁ hr.le]

end Interval
end Farhi
end
end PartFarhiInterval

/-! ## FarhiUpper -/
section PartFarhiUpper
/-! Sharp upper bounds and the equality cases from local flow estimates. -/
noncomputable section
open Finset
namespace Farhi
open Interval

theorem prime_finite_le {h : ℝ} (hh : 0 ≤ h) {S : Finset ℕ} (hS : ∀ n ∈ S, Nat.Prime n) :
    ∑ n ∈ S, w h n ≤ piSum h := by
  let f : S ↪ primes := ⟨fun n => ⟨n.val, hS n.val n.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun p : primes => p.val) he)⟩
  have hb := (prime_summable hh).sum_le_tsum (S.attach.map f)
    (fun p _ => (w_pos hh (primes_primitive.1 p p.property)).le)
  rw [sum_map] at hb
  simpa only [f, Function.Embedding.coeFn_mk, Finset.sum_attach] using hb

theorem primitive_subset {A B : Set ℕ} (hA : Primitive A) (hs : B ⊆ A) :
    Primitive B :=
  ⟨fun n hn => hA.1 n (hs hn), fun m hm n hn => hA.2 m (hs hm) n (hs hn)⟩

theorem finite_to_infinite {A : Set ℕ} (hA : Primitive A)
    {V : ℕ → ℝ} {c : ℝ} (hv : ∀ n, 2 ≤ n → 0 ≤ V n)
    (hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, V n ≤ c) :
    Summable (fun n : A => V n.val) ∧ (∑' n : A, V n.val) ≤ c := by
  have hm : ∀ S : Finset A, ∑ n ∈ S, V n.val ≤ c := by
    intro S
    rw [← sum_image (f := V) (g := fun n : A => n.val) Subtype.val_injective.injOn]
    apply hb
    intro n hn
    obtain ⟨a, _, rfl⟩ := mem_image.mp hn
    exact a.property
  have hs := summable_of_sum_le (fun n : A => hv n (hA.1 _ n.property)) hm
  exact ⟨hs, hs.tsum_le_of_sum_le hm⟩

theorem proper_primes {A : Set ℕ} (hs : A ⊆ primes) (hne : A ≠ primes)
    {h : ℝ} (hh : 0 ≤ h) : F h A < piSum h := by
  obtain ⟨p, hp, hpa⟩ := Set.not_subset.mp (fun h => hne (Set.Subset.antisymm hs h))
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, w h n ≤ piSum h - w h p := by
    intro S hS
    have hc := prime_finite_le hh (S := insert p S) (by
      intro n hn
      rcases mem_insert.mp hn with rfl | hn
      · exact hp
      · exact hs (hS hn))
    rw [sum_insert (fun h => hpa (hS h))] at hc
    linarith
  exact (finite_to_infinite (primitive_subset primes_primitive hs)
    (fun _ hn => (w_pos hh hn).le) hb).2.trans_lt
    (sub_lt_self _ (w_pos hh (primes_primitive.1 p hp)))

theorem ratio_decreases {h t : ℝ} (hh : 0 ≤ h) (ht : h ≤ t)
    (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) : ratio t h n ≤ ratio t h m := by
  have h1 := log_pos hm
  have h2 := log_pos (hm.trans hmn)
  have h3 : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmn)
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h3)]

theorem ratio_positive {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    {n : ℕ} (hn : 2 ≤ n) : 0 < ratio t h n :=
  div_pos (add_pos_of_pos_of_nonneg (log_pos hn) ht)
    (add_pos_of_pos_of_nonneg (log_pos hn) hh)

theorem rescale {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t)
    {n : ℕ} (hn : 2 ≤ n) : ratio t h n * w t n = w h n := by
  have := log_pos hn
  have hn' : 0 < n := by omega
  unfold ratio w
  field_simp

/-- Strictness is retained for infinite sets by summing the larger capacity
function first. This also proves convergence rather than relying on the
default value of a divergent real series. -/
theorem upper_at_or_below {t h : ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e (w t))
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming e n)
    (hh : 0 ≤ h) (ht : h ≤ t) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A ≤ piSum h ∧
    (F h A = piSum h ↔ A = primes) := by
  have ht0 := hh.trans ht
  let V := fun n => ratio t h n * capacity e (w t) n
  have hvlt : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w h n < V n := by
    intro n hn hp
    simp only [V, capacity, if_neg hp]
    rw [← rescale hh ht0 hn]
    exact mul_lt_mul_of_pos_left (hcomp n hn hp) (ratio_positive hh ht0 hn)
  have hv : ∀ n, 2 ≤ n → w h n ≤ V n := by
    intro n hn
    by_cases hp : n.Prime
    · simp only [V, capacity, if_pos hp, rescale hh ht0 hn, le_refl]
    exact (hvlt n hn hp).le
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, V n ≤ piSum h := by
    intro S hS
    refine (flow.cut (primitive_subset ha hS)
      (fun _ hn => (ratio_positive hh ht0 hn).le) (ratio_decreases hh ht)).trans ?_
    let Q := (down S).filter Nat.Prime
    have hq : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
    refine le_trans (sum_le_sum ?_) (prime_finite_le hh hq)
    exact fun p hp => (rescale hh ht0 (hq p hp).two_le).le
  obtain ⟨hs, hm⟩ := finite_to_infinite ha
    (fun n hn => (w_pos hh hn).le.trans (hv n hn)) hb
  have hle : (fun n : A => w h n.val) ≤ (fun n => V n.val) :=
    fun n => hv n (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le (fun n : A => (w_pos hh (ha.1 _ n.property)).le) hle
  refine ⟨hw, (hw.tsum_le_tsum hle hs).trans hm, ?_, fun h => by rw [h]; rfl⟩
  intro heq
  have hsub : A ⊆ primes := by
    intro n hn
    by_contra hp
    have hlt := hw.tsum_lt_tsum (i := ⟨n, hn⟩) hle (hvlt n (ha.1 n hn) hp) hs
    exact (hlt.trans_le hm).ne heq
  exact by_contra fun hne => (proper_primes hsub hne hh).ne heq

theorem upper_above {t h : ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e (w t))
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming e n)
    (ht : 0 ≤ t) (hr : piSum t = 1) (hh : t < h) {A : Set ℕ} (ha : Primitive A) :
    Summable (fun n : A => w h n.val) ∧ F h A < 1 := by
  obtain ⟨hs, hu, _⟩ := upper_at_or_below flow hcomp ht le_rfl ha
  rw [hr] at hu
  have he : (fun n : A => w h n.val) ≤ (fun n => w t n.val) :=
    fun n => w_anti ht hh.le (ha.1 _ n.property)
  have hw := hs.of_nonneg_of_le
    (fun n : A => (w_pos (ht.trans hh.le) (ha.1 _ n.property)).le) he
  refine ⟨hw, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha'⟩
  · simp [F]
  exact (hw.tsum_lt_tsum (i := ⟨a, ha'⟩) he (w_strictAnti ht hh (ha.1 a ha')) hs).trans_le hu

end Farhi
end
end PartFarhiUpper

/-! ## FarhiExtremal -/
section PartFarhiExtremal
/-! Assemble the equality and nonattainment assertions of Theorem 1. -/
noncomputable section
open Finset
namespace Farhi

/-- A set of actual values, so that `IsLUB` encodes both inequalities for the supremum. -/
def values (h : ℝ) : Set ℝ := {y | ∃ A : Set ℕ, Primitive A ∧ F h A = y}

/-- The three local comparisons for a flow before redistribution.
The first two bound the proposed change on each pair (2,p), (p,2).
The third pays for each composite with strictly positive slack. -/
structure Estimates (e : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (t : ℝ) : Prop where
  lo : ∀ p : ℕ, p.Prime → 2 < p → -e p (2*p) ≤ w t p - r p
  hi : ∀ p : ℕ, p.Prime → 2 < p → w t p - r p ≤ e 2 (2*p)
  comp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming e n

/-- Statement at a single shift. Convergence is part of the assertion. -/
def Sharp (t h : ℝ) : Prop :=
  (∀ A : Set ℕ, Primitive A → Summable (fun n : A => w h n.val)) ∧
  IsLUB (values h) (max (piSum h) 1) ∧
  (∀ A : Set ℕ, Primitive A → (F h A = max (piSum h) 1 ↔ h ≤ t ∧ A = primes)) ∧
  (BeatsPrimes h ↔ t < h)

/-- Upper bounds, equality cases and the lower bound together. -/
theorem sharp_of_flow {e : ℕ → ℕ → ℝ} {r : ℕ → ℝ}
    {t h : ℝ} (ht : 0 ≤ t) (hc : piSum t = 1)
    (flow : Flow e r) (hr : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, r p ≤ 1)
    (est : Estimates e r t) (hh : 0 ≤ h)
    (lower : ∀ M : ℝ, (∀ A : Set ℕ, Primitive A →
      Summable (fun n : A => w h n.val) ∧ F h A ≤ M) → 1 ≤ M) :
    Sharp t h := by
  have hs := (prime_summable ht).hasSum
  change HasSum _ (piSum t) at hs
  rw [hc] at hs
  obtain ⟨f, hf, he⟩ := transfer flow hr hs est.lo est.hi
  have hcomp : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → w t n < incoming f n := by
    intro n hn hp
    rw [he]
    exact est.comp n hn hp
  unfold Sharp
  rcases le_or_gt h t with hle | hgt
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_at_or_below hf hcomp hh hle ha
    have hp := prime_strict.antitoneOn hh ht hle
    rw [hc] at hp
    rw [max_eq_left hp]
    refine ⟨fun A ha => (hu A ha).1, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨A, ha, rfl⟩
      exact (hu A ha).2.1
    · exact fun _ hub => hub (show piSum h ∈ values h from ⟨primes, primes_primitive, rfl⟩)
    · intro A ha
      simp only [hle, true_and, (hu A ha).2.2]
    · constructor
      · rintro ⟨A, ha, hlt⟩
        exact False.elim ((hu A ha).2.1.not_gt hlt)
      · exact fun hlt => False.elim (hle.not_gt hlt)
  · have hu := fun (A : Set ℕ) (ha : Primitive A) => upper_above hf hcomp ht hc hgt ha
    have hp := prime_strict ht hh hgt
    rw [hc] at hp
    rw [max_eq_right hp.le]
    refine ⟨fun A ha => (hu A ha).1, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨A, ha, rfl⟩
      exact (hu A ha).2.le
    · intro M hub
      exact lower M (fun A ha => ⟨(hu A ha).1, hub ⟨A, ha, rfl⟩⟩)
    · intro A ha
      simp only [(hu A ha).2.ne, not_le.mpr hgt, false_and]
    · refine ⟨fun _ => hgt, fun _ => ?_⟩
      by_contra hn
      exact hp.not_ge (lower (piSum h) (fun A ha =>
        ⟨(hu A ha).1, le_of_not_gt fun hlt => hn ⟨A, ha, hlt⟩⟩))

end Farhi
end
end PartFarhiExtremal

/-! ## FarhiDirichlet -/
section PartFarhiDirichlet
/-!
# A lower bound for the weighted Dirichlet series

The weights are `z ^ Ω n`. A local logarithmic comparison of Euler factors
costs at most `2 * (1 - z) / p^2` per prime. Its total cost tends to zero as
`z` approaches one. We bound the ordinary series from below by telescoping
successive differences of inverse real powers.
-/

noncomputable section
open Finset Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi

def dTerm (z t : ℝ) (n : ℕ) : ℝ := z ^ Ω n * (n : ℝ) ^ (-(1 + t))

def dirichlet (z t : ℝ) : ℝ := ∑' n : ℕ, dTerm z t n

theorem dTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (t : ℝ) (n : ℕ) : 0 ≤ dTerm z t n := by
  unfold dTerm
  positivity

theorem dTerm_zero (z : ℝ) {t : ℝ} (ht : 0 < t) : dTerm z t 0 = 0 := by
  have h : -(1 + t) ≠ 0 := by linarith
  rw [dTerm, Nat.cast_zero, Real.zero_rpow h, mul_zero]

@[simp] theorem dTerm_one (z t : ℝ) : dTerm z t 1 = 1 := by simp [dTerm]

theorem dTerm_summable {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (ht : 0 < t) :
    Summable (dTerm z t) := by
  refine Summable.of_nonneg_of_le (dTerm_nonneg hz t) ?_
    (Real.summable_nat_rpow.mpr (show -(1 + t) < -1 by linarith))
  intro n
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz hz')

theorem dirichlet_pos {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (ht : 0 < t) :
    0 < dirichlet z t := by
  have h := (dTerm_summable hz hz' ht).le_tsum 1 (fun i _ => dTerm_nonneg hz t i)
  rw [dTerm_one] at h
  exact zero_lt_one.trans_le h

private def dChar (z : ℝ) {t : ℝ} (ht : 0 < t) : ℕ →*₀ ℝ where
  toFun := dTerm z t
  map_zero' := dTerm_zero z ht
  map_one' := dTerm_one z t
  map_mul' := by
    intro m n
    by_cases hm : m = 0
    · simp [hm, dTerm_zero z ht]
    by_cases hn : n = 0
    · simp [hn, dTerm_zero z ht]
    unfold dTerm
    rw [ArithmeticFunction.cardFactors_mul hm hn, pow_add, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring

private theorem product_limit {z t : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - dTerm z t p)⁻¹)
      atTop (𝓝 (dirichlet z t)) :=
  by
    apply EulerProduct.eulerProduct_completely_multiplicative (f := dChar z ht)
    refine (dTerm_summable hz hz' ht).congr ?_
    intro n
    exact (Real.norm_of_nonneg (dTerm_nonneg hz t n)).symm

private theorem power_step {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    x ^ (-t) - (x+1) ^ (-t) ≤ t * x ^ (-(1+t)) := by
  have hpos : 0 < (x+1)/x := by positivity
  have hlog : Real.log ((x+1)/x) ≤ 1/x := by
    refine le_trans (Real.log_le_sub_one_of_pos hpos) ?_
    apply le_of_eq
    field_simp
    ring
  have h : 1 - t/x ≤ ((x+1)/x) ^ (-t) := by
    rw [Real.rpow_def_of_pos hpos]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hmul := mul_le_mul_of_nonneg_right hlog ht.le
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]
  rw [Real.div_rpow (by positivity) hx.le] at h
  have h' := (le_div_iff₀ (Real.rpow_pos_of_pos hx (-t))).1 h
  rw [show -(1+t) = -t - 1 by ring, Real.rpow_sub_one hx.ne']
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

private theorem zeta_ge {t : ℝ} (ht : 0 < t) : 1 / t ≤ dirichlet 1 t := by
  have hsum := dTerm_summable zero_le_one le_rfl ht
  have hfin (N : ℕ) : 1 - ((N : ℝ)+1)^(-t) ≤ t * dirichlet 1 t := by
    calc
      _ = ∑ k ∈ range N, (((k : ℝ)+1)^(-t) - (((k+1 : ℕ) : ℝ)+1)^(-t)) := by
        rw [sum_range_sub' (fun k : ℕ => ((k : ℝ)+1)^(-t))]
        simp
      _ ≤ ∑ k ∈ range N, t * dTerm 1 t (k+1) := by
        refine sum_le_sum fun k _ => ?_
        simpa only [dTerm, one_pow, one_mul, Nat.cast_add, Nat.cast_one] using
          (power_step (x := (k : ℝ)+1) (by positivity) ht)
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ ht.le
        have h := hsum.sum_le_tsum ((range N).image Nat.succ)
          (fun i _ => dTerm_nonneg zero_le_one t i)
        rw [sum_image Nat.succ_injective.injOn] at h
        exact h
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ)+1)^(-t)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ht).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := le_of_tendsto (tendsto_const_nhds.sub hlim) (Eventually.of_forall hfin)
  rw [sub_zero, mul_comm] at h
  exact (div_le_iff₀ ht).mpr h

private theorem log_factor_le {q z : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hz' : z ≤ 1) :
    z * Real.log (1 - q)⁻¹ - (1 - z) * (2 * q^2) ≤ Real.log (1 - z*q)⁻¹ := by
  have h : 0 < 1 - q := by linarith
  have h' : 0 < 1 - z*q := by nlinarith
  have hl : Real.log (1 - z*q) - Real.log (1 - q) ≤
      (1-z) * (q / (1-q)) := by
    rw [← Real.log_div h'.ne' h.ne']
    refine le_trans (Real.log_le_sub_one_of_pos (div_pos h' h)) ?_
    apply le_of_eq
    field_simp
    ring
  have hb : q / (1-q) ≤ q + 2*q^2 := by
    rw [div_le_iff₀ h]
    nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq')]
  rw [Real.log_inv, Real.log_inv]
  have hz := sub_nonneg.mpr hz'
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hz,
    mul_le_mul_of_nonneg_left hb hz]


private theorem q_le_inv {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    (p : ℝ)^(-(1+t)) ≤ (p : ℝ)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

private theorem q_le_half {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    (p : ℝ)^(-(1+t)) ≤ 1 / 2 := by
  refine le_trans (q_le_inv hp ht) ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private theorem prime_factor_pos {p : ℕ} (hp : p.Prime) {z t : ℝ} (hz' : z ≤ 1)
    (ht : 0 < t) : 0 < 1 - dTerm z t p := by
  rw [dTerm, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]
  exact sub_pos.mpr ((mul_le_of_le_one_left (by positivity) hz').trans_lt
    ((q_le_half hp ht).trans_lt (by norm_num)))

private theorem prime_log_le {p : ℕ} (hp : p.Prime) {z t : ℝ} (hz' : z ≤ 1)
    (ht : 0 < t) :
    z * Real.log (1 - dTerm 1 t p)⁻¹ - (1-z) * (2 * (1 / (p : ℝ)^2)) ≤
      Real.log (1 - dTerm z t p)⁻¹ := by
  simp only [dTerm, one_mul, ArithmeticFunction.cardFactors_apply_prime hp, pow_one]
  refine le_trans ?_ (log_factor_le (by positivity) (q_le_half hp ht) hz')
  apply sub_le_sub le_rfl
  have hz := sub_nonneg.mpr hz'
  rw [one_div, ← inv_pow]
  gcongr
  exact q_le_inv hp ht

/-- A fixed convergent error majorant. Its exact value is immaterial. -/
def eulerCost : ℝ := ∑' n : ℕ, 2 * (1 / (n : ℝ)^2)

private theorem log_product_le (N : ℕ) {z t : ℝ} (hz' : z ≤ 1) (ht : 0 < t) :
    z * Real.log (∏ p ∈ N.primesBelow, (1 - dTerm 1 t p)⁻¹) - (1-z) * eulerCost ≤
      Real.log (∏ p ∈ N.primesBelow, (1 - dTerm z t p)⁻¹) := by
  have hn (u : ℝ) (hu : u ≤ 1) : ∀ p ∈ N.primesBelow, (1 - dTerm u t p)⁻¹ ≠ 0 :=
    fun _ hp => (inv_pos.mpr (prime_factor_pos (Nat.prime_of_mem_primesBelow hp) hu ht)).ne'
  rw [Real.log_prod (hn 1 le_rfl), Real.log_prod (hn z hz')]
  have hs : Summable (fun n : ℕ => 2 * (1 / (n : ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
  have hc := hs.sum_le_tsum N.primesBelow (fun _ _ => by positivity)
  apply le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hz')))
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun p hp => prime_log_le (Nat.prime_of_mem_primesBelow hp) hz' ht

/-- The weighted Euler product is at least the `z`th power of the ordinary
series times an error factor that tends to one. -/
theorem dirichlet_ge {z t : ℝ} (hz : 0 < z) (hz' : z < 1) (ht : 0 < t) :
    Real.exp (-(1-z) * eulerCost) * t ^ (-z) ≤ dirichlet z t := by
  have h1 := dirichlet_pos zero_le_one le_rfl ht
  have h2 := dirichlet_pos hz.le hz'.le ht
  have hprod : z * Real.log (dirichlet 1 t) - (1-z) * eulerCost ≤
      Real.log (dirichlet z t) :=
    le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.mul ((product_limit zero_le_one le_rfl ht).log h1.ne')).sub
        tendsto_const_nhds)
      ((product_limit hz.le hz'.le ht).log h2.ne')
      (Eventually.of_forall fun N => log_product_le N hz'.le ht)
  have hzeta := Real.log_le_log (by positivity) (zeta_ge ht)
  rw [one_div, Real.log_inv] at hzeta
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.le_log_iff_exp_le h2]
  linarith [mul_le_mul_of_nonneg_left hzeta hz.le]

end Farhi
end
end PartFarhiDirichlet

/-! ## FarhiGeometric -/
section PartFarhiGeometric
/-!
# Two telescoping estimates on a geometric partition

Use the points `t r = δ z^r`. The exponential estimate bounds our finite
quadrature from above. The power estimate bounds the same quadrature from
below when the integrand is the Dirichlet series.
-/

noncomputable section
open Finset Filter Topology
namespace Farhi.Grid

def t (δ z : ℝ) (r : ℕ) := δ * z^r
def gap (δ z : ℝ) (r : ℕ) := t δ z r - t δ z (r+1)

variable {δ z : ℝ}

@[simp] theorem t_zero (δ z : ℝ) : t δ z 0 = δ := by simp [t]

theorem t_succ (δ z : ℝ) (r : ℕ) : t δ z (r+1) = t δ z r * z := by
  simp [t, pow_succ, mul_assoc]

theorem t_pos (hδ : 0 < δ) (hz : 0 < z) (r : ℕ) : 0 < t δ z r := by
  unfold t
  positivity

theorem t_le (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (r : ℕ) : t δ z r ≤ δ :=
  mul_le_of_le_one_right hδ.le (pow_le_one₀ hz.le hz'.le)

theorem t_lim (δ : ℝ) (hz : 0 < z) (hz' : z < 1) :
    Tendsto (t δ z) atTop (𝓝 0) := by
  simpa only [t, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz').const_mul δ

theorem gap_pos (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (r : ℕ) :
    0 < gap δ z r := by
  rw [gap, t_succ, ← mul_one (t δ z r)] -- simplify after factoring
  simpa using sub_pos.mpr (mul_lt_of_lt_one_right (t_pos hδ hz r) hz')

theorem gap_sum (δ z : ℝ) (N : ℕ) :
    ∑ r ∈ range N, gap δ z r = δ - t δ z N := by
  unfold gap
  rw [sum_range_sub', t_zero]

private theorem exp_step {a : ℝ} (δ z : ℝ) (r : ℕ) :
    a * (gap δ z r * Real.exp (-t δ z r * a)) ≤
      Real.exp (-t δ z (r+1) * a) - Real.exp (-t δ z r * a) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (gap δ z r * a))
    (Real.exp_pos (-t δ z r * a)).le
  rw [← Real.exp_add, show gap δ z r * a + -t δ z r * a =
    -t δ z (r+1) * a by unfold gap; ring] at h
  linarith

theorem exp_sum_le (hδ : 0 < δ) (hz : 0 < z) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∑ r ∈ range N, gap δ z r * Real.exp (-t δ z r * a)) ≤ 1 / a := by
  rw [le_div_iff₀ ha, mul_comm, mul_sum]
  refine le_trans (sum_le_sum fun r _ => exp_step (a := a) δ z r) ?_
  rw [sum_range_sub (fun r => Real.exp (-t δ z r * a))]
  have he : Real.exp (-t δ z N * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (t_pos hδ hz N).le) ha.le)
  exact (sub_le_self _ (Real.exp_pos _).le).trans he

private theorem small_gap (hz : 0 < z) (hz' : z < 1) :
    z * (1 - z ^ (1-z)) ≤ (1-z)^2 := by
  rw [Real.rpow_def_of_pos hz]
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hz) hz.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hz.ne'] at h
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz'.le),
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log z * (1-z))) hz.le]

private theorem power_step (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (r : ℕ) :
    z * (t δ z r ^ (1-z) - t δ z (r+1) ^ (1-z)) ≤
      (1-z) * (gap δ z r * t δ z r ^ (-z)) := by
  have ht := t_pos hδ hz r
  rw [gap, t_succ, Real.mul_rpow ht.le hz.le]
  have hpow : t δ z r ^ (1-z) = t δ z r * t δ z r ^ (-z) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
  rw [hpow]
  have h := mul_le_mul_of_nonneg_right (small_gap hz hz') (show
    0 ≤ t δ z r * t δ z r ^ (-z) by positivity)
  linarith only [h]

theorem power_sum_ge (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1) (N : ℕ) :
    z * (δ ^ (1-z) - t δ z N ^ (1-z)) ≤
      (1-z) * ∑ r ∈ range N, gap δ z r * t δ z r ^ (-z) := by
  have h := sum_le_sum (s := range N) fun r _ => power_step hδ hz hz' r
  rw [← mul_sum, ← mul_sum, sum_range_sub' (fun r => t δ z r ^ (1-z)), t_zero] at h
  exact h

end Farhi.Grid
end
end PartFarhiGeometric

/-! ## FarhiLayers -/
section PartFarhiLayers
/-!
# Abel sums of the layers

Grouping an arbitrary finite sample by total prime factor count bounds
its translated generating sum by a geometric series. The same estimate
proves convergence of the generating sum.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace Farhi

/-- Every positive level of the total prime factor count is primitive. -/
theorem primitive_layer {A : Set ℕ} {k : ℕ} (hk : 0 < k)
    (ha : ∀ n ∈ A, Ω n = k) : Primitive A := by
  have h₂ (n : ℕ) (hn : n ∈ A) : 2 ≤ n :=
    cardFactors_pos_iff_one_lt.mp ((ha n hn).symm ▸ hk)
  refine ⟨h₂, ?_⟩
  intro m hm n hn hd
  have hm₂ := h₂ m hm
  have hn₂ := h₂ n hn
  obtain ⟨d, rfl⟩ := hd
  have hd₀ : d ≠ 0 := by intro h; rw [h, mul_zero] at hn₂; omega
  have he := ha (m * d) hn
  rw [cardFactors_mul (by omega) hd₀, ha m hm] at he
  have hd₁ := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega : Ω d = 0)).resolve_left hd₀
  rw [hd₁, mul_one]

/-- A bound only on finite samples of a single positive layer. -/
def LayerCeiling (h M : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ S : Finset ℕ, (∀ n ∈ S, Ω n = k) → ∑ n ∈ S, w h n ≤ M

theorem layer_ceiling_of_primitive {h M : ℝ}
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    LayerCeiling h M := by
  intro k hk S hs
  have h := (hM ↑S (primitive_layer hk hs)).2
  unfold F at h
  rwa [Finset.tsum_subtype'] at h

theorem layer_bound_of_ceiling {h M z : ℝ} (hh : 0 ≤ h) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) :
    Summable (fun n : ℕ => if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ∧
    (∑' n : ℕ, if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ≤ M * z / (1 - z) := by
  let g (n : ℕ) := if n = 1 then (0 : ℝ) else z ^ Ω n * w h n
  have hg : 0 ≤ g := by
    intro n
    change 0 ≤ g n
    by_cases hn : 2 ≤ n
    · unfold g
      rw [if_neg (show n ≠ 1 by omega)]
      exact mul_nonneg (pow_nonneg hz.le _) (w_pos hh hn).le
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [g, w]
  have hsum (T : Finset ℕ) :
      (∑ n ∈ T, g n) ≤ M * z / (1 - z) := by
    let S := T.filter fun n => 2 ≤ n
    have hS : (∑ n ∈ S, g n) = ∑ n ∈ T, g n := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn' => ?_
      have hn₂ : ¬ 2 ≤ n := fun hn₂ => hn' (Finset.mem_filter.mpr ⟨hn, hn₂⟩)
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [g, w]
    let K (n : ℕ) := Ω n - 1
    have hmap : ∀ n ∈ S, K n ∈ S.image K := fun _ => Finset.mem_image_of_mem K
    rw [← hS, ← Finset.sum_fiberwise_of_maps_to hmap g]
    calc
      _ ≤ ∑ k ∈ S.image K, M * z * z ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        let L := S.filter fun n => K n = k
        have he (n : ℕ) (hn : n ∈ L) : Ω n = k + 1 := by
          obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
          have hn' : 2 ≤ n := (Finset.mem_filter.mp hn).2
          have hpos := cardFactors_pos_iff_one_lt.mpr hn'
          unfold K at he
          omega
        have hp : Primitive ↑L := primitive_layer (Nat.zero_lt_succ k) he
        have hb : (∑ n ∈ L, w h n) ≤ M := hM _ (Nat.zero_lt_succ k) L he
        calc
          _ = z ^ (k + 1) * ∑ n ∈ L, w h n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn2 := hp.1 n hn
            unfold g
            rw [if_neg (show n ≠ 1 by omega), he n hn]
          _ ≤ z ^ (k + 1) * M := mul_le_mul_of_nonneg_left hb (pow_nonneg hz.le _)
          _ = _ := by rw [pow_succ]; ring
      _ = M * z * ∑ k ∈ S.image K, z ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ M * z * ∑' k : ℕ, z ^ k := by
        have hm : 0 ≤ M := by
          simpa using hM 1 Nat.one_pos ∅ (by simp)
        exact mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hz.le hz').sum_le_tsum _ fun _ _ => pow_nonneg hz.le _)
          (mul_nonneg hm hz.le)
      _ = _ := by rw [tsum_geometric_of_lt_one hz.le hz', div_eq_mul_inv]
  exact ⟨summable_of_sum_le hg hsum, Real.tsum_le_of_sum_le hg hsum⟩

theorem layer_bound {h M z : ℝ} (hh : 0 ≤ h) (hz : 0 < z) (hz' : z < 1)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    Summable (fun n : ℕ => if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ∧
    (∑' n : ℕ, if n = 1 then (0 : ℝ) else z ^ Ω n * w h n) ≤ M * z / (1 - z) :=
  layer_bound_of_ceiling hh hz hz' (layer_ceiling_of_primitive hM)

end Farhi
end
end PartFarhiLayers

/-! ## FarhiLower -/
section PartFarhiLower
/-!
# Every upper bound for translated primitive sums is at least one

We take finite geometric quadratures of the Dirichlet series with coefficients
`z ^ Ω n`. Above, we group by the primitive layers `Ω n = k`. Below, we use
the weighted Euler product. First send the number of grid points to infinity,
then let `z` increase to one, then let the right endpoint `δ` decrease to zero.
-/

noncomputable section
open Finset Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi
namespace Grid

variable {h M z δ : ℝ}

private theorem summand_le (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (N n : ℕ) :
    (∑ r ∈ range N, gap δ z r * (Real.exp (-δ*h) *
      (if n = 1 then 0 else dTerm z (t δ z r) n))) ≤
      if n = 1 then 0 else z ^ Ω n * w h n := by
  by_cases h1 : n = 1
  · simp [h1]
  by_cases h0 : n = 0
  · simp only [h0, dTerm_zero z (t_pos hδ hz _)]
    simp [w]
  have hn : 2 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have ha : 0 < Real.log n + h := add_pos_of_pos_of_nonneg (log_pos hn) hh
  simp only [if_neg h1]
  calc
    _ ≤ (z ^ Ω n / (n : ℝ)) * ∑ r ∈ range N,
        gap δ z r * Real.exp (-t δ z r * (Real.log n + h)) := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      have ht := t_le hδ hz hz' r
      have hg := gap_pos hδ hz hz' r
      calc
        _ ≤ gap δ z r * (Real.exp (-t δ z r*h) * dTerm z (t δ z r) n) := by
          have hd := dTerm_nonneg hz.le (t δ z r) n
          gcongr
        _ = _ := by
          rw [dTerm, show -(1+t δ z r) = -t δ z r - 1 by ring,
            Real.rpow_sub_one hn'.ne', Real.rpow_def_of_pos hn',
            show -t δ z r * (Real.log n + h) =
              -t δ z r*h + Real.log n * -t δ z r by ring, Real.exp_add]
          ring
    _ ≤ (z ^ Ω n / (n : ℝ)) * (1 / (Real.log n + h)) :=
      mul_le_mul_of_nonneg_left (exp_sum_le hδ hz ha N) (by positivity)
    _ = _ := by simp only [w, div_eq_mul_inv, mul_inv_rev]; ring

private theorem quadrature_le (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) (N : ℕ) :
    (∑ r ∈ range N, gap δ z r * (Real.exp (-δ*h) * (dirichlet z (t δ z r) - 1))) ≤
      M * z / (1-z) := by
  obtain ⟨hs, hb⟩ := layer_bound_of_ceiling hh hz hz' hM
  apply le_trans _ hb
  refine hasSum_le (summand_le hh hδ hz hz' N) ?_ hs.hasSum
  refine hasSum_sum fun r _ => ?_
  have hs' := hasSum_ite_sub_hasSum
    (dTerm_summable hz.le hz'.le (t_pos hδ hz r)).hasSum 1
  rw [dTerm_one] at hs'
  exact (hs'.mul_left _).mul_left _

private theorem estimate (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) (N : ℕ) :
    Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
      (z * (δ^(1-z) - t δ z N ^ (1-z))) - (1-z) * δ) ≤ M * z := by
  have hz0 := sub_pos.mpr hz'
  have hsum : Real.exp (-(1-z) * eulerCost) *
      (∑ r ∈ range N, gap δ z r * t δ z r ^ (-z)) - δ ≤
      ∑ r ∈ range N, gap δ z r * (dirichlet z (t δ z r) - 1) := by
    have hg : ∑ r ∈ range N, gap δ z r ≤ δ := by
      rw [gap_sum]
      exact sub_le_self _ (t_pos hδ hz N).le
    apply le_trans (sub_le_sub le_rfl hg)
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [mul_sub, mul_one, mul_left_comm]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (dirichlet_ge hz hz' (t_pos hδ hz r))
      (gap_pos hδ hz hz' r).le) le_rfl
  have hq := (le_div_iff₀ hz0).mp (quadrature_le hh hδ hz hz' hM N)
  rw [show (∑ r ∈ range N, gap δ z r * (Real.exp (-δ*h) * (dirichlet z (t δ z r) - 1))) =
    Real.exp (-δ*h) * (∑ r ∈ range N, gap δ z r * (dirichlet z (t δ z r) - 1)) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _] at hq
  have hp := power_sum_ge hδ hz hz' N
  calc
    _ ≤ Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
        ((1-z) * ∑ r ∈ range N, gap δ z r * t δ z r ^ (-z)) - (1-z) * δ) := by
      gcongr
    _ = (Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
        (∑ r ∈ range N, gap δ z r * t δ z r ^ (-z)) - δ)) * (1-z) := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le) hz0.le) hq

theorem geometric_bound_of_ceiling (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : LayerCeiling h M) :
    Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
      (z * δ^(1-z)) - (1-z) * δ) ≤ M * z := by
  have hlim : Tendsto (fun N => t δ z N ^ (1-z)) atTop (𝓝 0) := by
    have hp : 0 < 1-z := sub_pos.mpr hz'
    simpa only [Real.zero_rpow hp.ne'] using
      (t_lim δ hz hz').rpow_const (p := 1-z) (Or.inr hp.le)
  have hlim' := (((tendsto_const_nhds (x := δ^(1-z))).sub hlim).const_mul z).const_mul
    (Real.exp (-(1-z) * eulerCost))
  have hlim'' := (hlim'.sub (tendsto_const_nhds (x := (1-z)*δ))).const_mul (Real.exp (-δ*h))
  simpa only [sub_zero] using le_of_tendsto hlim''
    (Eventually.of_forall (estimate hh hδ hz hz' hM))

theorem exp_le_of_ceiling (hh : 0 ≤ h) (hδ : 0 < δ)
    (hM : LayerCeiling h M) :
    Real.exp (-δ*h) ≤ M := by
  have hi : Tendsto (fun z : ℝ => z) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hl := ((hs.neg.mul_const eulerCost).rexp.mul
    (hi.mul ((tendsto_const_nhds (x := δ)).rpow hs (Or.inl hδ.ne')))).sub (hs.mul_const δ)
  have he := hl.const_mul (Real.exp (-δ*h))
  have hlim := hi.const_mul M
  have hle := le_of_tendsto_of_tendsto he hlim (by
    filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with z hz hz'
    exact geometric_bound_of_ceiling hh hδ hz hz' hM)
  simpa using hle

theorem geometric_bound (hh : 0 ≤ h) (hδ : 0 < δ) (hz : 0 < z) (hz' : z < 1)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    Real.exp (-δ*h) * (Real.exp (-(1-z) * eulerCost) *
      (z * δ^(1-z)) - (1-z) * δ) ≤ M * z :=
  geometric_bound_of_ceiling hh hδ hz hz' (layer_ceiling_of_primitive hM)

theorem exp_le (hh : 0 ≤ h) (hδ : 0 < δ)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    Real.exp (-δ*h) ≤ M :=
  exp_le_of_ceiling hh hδ (layer_ceiling_of_primitive hM)

end Grid

/-- The sharp universal lower bound, independent of the prime crossing and
of any transport construction. -/
theorem lower_one_of_ceiling {h M : ℝ} (hh : 0 ≤ h)
    (hM : LayerCeiling h M) :
    1 ≤ M := by
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hle := le_of_tendsto ((hi.neg.mul_const h).rexp) (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Grid.exp_le_of_ceiling hh hδ hM)
  simpa using hle

theorem lower_one {h M : ℝ} (hh : 0 ≤ h)
    (hM : ∀ A, Primitive A → Summable (fun n : A => w h n.val) ∧ F h A ≤ M) :
    1 ≤ M :=
  lower_one_of_ceiling hh (layer_ceiling_of_primitive hM)

end Farhi
end
end PartFarhiLower

/-! ## FarhiRootFlow -/
section PartFarhiRootFlow
/-! The analytic estimates give a specific flow, with quantitative slack at
edges 2 → 2p. The root equation fixes the total starting mass. -/

noncomputable section
namespace Farhi

structure Root (t : ℝ) : Prop where
  low : 0.78 < t
  high : t < 0.90
  eq : piSum t = 1

namespace Root
open Kernel Transform

variable {t : ℝ} (ht : Root t)

theorem pos (ht : Root t) : 0 < t := lt_trans (by norm_num) ht.low

theorem nonneg (ht : Root t) : 0 ≤ t := ht.pos.le

theorem local_estimates (ht : Root t) : Estimates E r t where
  lo := Kernel.lo ht.nonneg ht.high.le
  hi := Kernel.hi ht.low.le
  comp n hn hc := (w_anti (by norm_num) ht.low.le hn).trans_lt (composite n hn hc)

theorem sharp (ht : Root t) {h : ℝ} (hh : 0 ≤ h) : Sharp t h :=
  sharp_of_flow ht.nonneg ht.eq Kernel.flow Kernel.root ht.local_estimates hh
    (fun _ hM => lower_one hh hM)

/-- The actual edge array used after reordering. -/
def routed (t : ℝ) := Transfer.move E (fun p => w t p - r p)

theorem routed_flow (ht : Root t) : Flow (routed t) (w t) := by
  have h := (prime_summable ht.nonneg).hasSum
  change HasSum _ (piSum t) at h
  rw [ht.eq] at h
  exact flow_move Kernel.flow Kernel.root h ht.local_estimates.lo ht.local_estimates.hi

theorem routed_incoming (t : ℝ) (n : ℕ) : incoming (routed t) n = incoming E n :=
  Transfer.move_incoming _ _ _

theorem routed_composite (ht : Root t) (n : ℕ) (hn : 2 ≤ n) (hc : ¬n.Prime) :
    w t n < incoming (routed t) n := by
  rw [routed_incoming]
  exact ht.local_estimates.comp n hn hc

theorem routed_odd {p q : ℕ} (t : ℝ) (hp : p.Prime) (hp2 : 2 < p) (hq2 : 2 < q) :
    routed t p (p*q) = E p (p*q) := by
  have he : p*q ≠ 2*p := by
    rw [Nat.mul_comm 2 p]
    exact (Nat.mul_lt_mul_of_pos_left hq2 hp.pos).ne'
  simp [routed, Transfer.move_odd E _ hp hp2, he]

theorem routed_step {m n : ℕ} (t : ℝ) (hne : routed t m n ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ n = m*p := by
  let d := fun p => w t p - r p
  by_cases h : E m n = 0
  · by_cases hz : Transfer.delta d n = 0
    · exact (hne (by unfold d at hz; simp [routed, Transfer.move, h, hz])).elim
    obtain ⟨hn, hp, _⟩ := Transfer.delta_ne hz
    by_cases he : m = 2
    · exact ⟨_, hp, he.symm ▸ hn⟩
    by_cases he' : m = n/2
    · exact ⟨2, Nat.prime_two, hn.trans (by rw [he', Nat.mul_comm])⟩
    exact (hne (by simp [routed, Transfer.move, h, he, he'])).elim
  unfold E at h
  split at h
  · rename_i hm
    exact ⟨_, hm.2.2, (Nat.mul_div_cancel' hm.2.1).symm⟩
  exact (h rfl).elim

theorem routed_into_two (ht : Root t) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    0 < routed t p (p*2) := by
  rw [Nat.mul_comm p, routed, Transfer.move_odd _ _ hp hp2, if_pos rfl]
  linarith only [lo_strict ht.nonneg ht.high.le p hp hp2]

theorem routed_from_two (ht : Root t) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    0.01 * w t p ≤ routed t 2 (2*p) := by
  have hs := log_prime_ge_one hp2
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h := (possible_margin hs).trans_le (prime_upper p hp hp2)
  have hw : (p:ℝ) * (1.01 * w 0.78 p) = 1.01 / (Real.log p + 0.78) := by
    unfold w
    field_simp
  rw [← hw] at h
  rw [routed, Transfer.move_two, Transfer.delta_eq _ hp hp2]
  linarith only [lt_of_mul_lt_mul_left h hp'.le, w_anti (by norm_num) ht.low.le hp.two_le]

end Root
end Farhi
end
end PartFarhiRootFlow

/-! ## FarhiMain -/
section PartFarhiMain
/-!
# Sharp translated Erdős sums on primitive sets

The threshold is defined by the equation for the prime series. We use
sets of naturals with every member at least 2. The public statement includes
summability of every series, existence of the least upper bound, the exact
equality cases, and the set of shifts for which some set beats the primes.
-/
noncomputable section
namespace Farhi

/-- The unique shift where the prime sum is one. -/
def threshold : ℝ := Classical.choose crossing_enclosed

theorem threshold_spec : Root threshold := by
  obtain ⟨hl, hu, he⟩ := Classical.choose_spec crossing_enclosed
  exact ⟨hl, hu, he⟩

theorem threshold_unique {t : ℝ} (ht : 0 ≤ t) : piSum t = 1 ↔ t = threshold :=
  ⟨fun he => crossing_unique ht threshold_spec.nonneg he threshold_spec.eq,
    fun he => he.symm ▸ threshold_spec.eq⟩

/-- Sharp translated Erdős inequality, least upper bound, and all equality cases. -/
theorem sharp_erdos_sums {h : ℝ} (hh : 0 ≤ h) :
    (∀ A : Set ℕ, Primitive A → Summable (fun n : A => w h n.val)) ∧
    IsLUB {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ F h A = y} (max (piSum h) 1) ∧
    (∀ A : Set ℕ, Primitive A → (F h A = max (piSum h) 1 ↔ h ≤ threshold ∧ A = primes)) ∧
    ((∃ A : Set ℕ, Primitive A ∧ piSum h < F h A) ↔ threshold < h) :=
  threshold_spec.sharp hh

/-- Farhi's exceptional set is the open ray above the crossing. -/
theorem farhi_interval :
    {h : ℝ | 0 ≤ h ∧ ∃ A : Set ℕ, Primitive A ∧ piSum h < F h A} =
      Set.Ioi threshold := by
  ext h
  exact ⟨fun hh => (sharp_erdos_sums hh.1).2.2.2.mp hh.2, fun he =>
    ⟨threshold_spec.nonneg.trans he.le,
      (sharp_erdos_sums (threshold_spec.nonneg.trans he.le)).2.2.2.mpr he⟩⟩

/-- Above the crossing, every primitive set has a strictly better competitor. -/
theorem no_maximizer {h : ℝ} (hh : threshold < h) {A : Set ℕ} (ha : Primitive A) :
    ∃ B : Set ℕ, Primitive B ∧ F h A < F h B := by
  have h0 := threshold_spec.nonneg.trans hh.le
  obtain ⟨_, ⟨hu,hl⟩, he, _⟩ := sharp_erdos_sums h0
  by_contra hn
  have hb : F h A ∈ upperBounds (values h) := by
    rintro _ ⟨B, hB, rfl⟩
    exact le_of_not_gt fun h => hn ⟨B, hB, h⟩
  exact hh.not_ge (((he A ha).mp (le_antisymm (hu ⟨A, ha, rfl⟩) (hl hb))).1)

end Farhi
end
end PartFarhiMain

/-! ## FarhiHighLayers -/
section PartFarhiHighLayers
/-!
# Arbitrarily high homogeneous challengers

Each fixed layer sum tends to zero as the shift increases. Applying the
Dirichlet-series lower bound at a larger shift then forces a high layer to
beat any assigned threshold below one.
-/

noncomputable section
open Finset Filter Topology
open scoped ArithmeticFunction.Omega
namespace Farhi

def layer (k : ℕ) : Set ℕ := {n | Ω n = k}

theorem layer_primitive {k : ℕ} (hk : 0 < k) : Primitive (layer k) :=
  primitive_layer hk (fun _ hn => hn)

theorem layer_disjoint {k : ℕ} (hk : 1 < k) : Disjoint primes (layer k) := by
  refine Set.disjoint_left.mpr fun n hp hn => ?_
  exact hk.ne ((ArithmeticFunction.cardFactors_apply_prime hp).symm.trans hn)

variable {t h c : ℝ} {A B : Set ℕ}

theorem F_tendsto_zero (ht : Root t) (ha : Primitive A) :
    Tendsto (fun H : ℝ => F H A) atTop (𝓝 0) := by
  have hdom : ∀ᶠ H in atTop, ∀ n : A, ‖w H n.val‖ ≤ w 0 n.val := by
    filter_upwards [eventually_ge_atTop 0] with H hH n
    have hn := ha.1 _ n.property
    rw [Real.norm_of_nonneg (w_pos hH hn).le]
    exact w_anti le_rfl hH hn
  have hlim : ∀ n : A, Tendsto (fun H => w H n.val) atTop (𝓝 0) := by
    intro n
    have hn := ha.1 _ n.property
    have hp : 0 < (n.val : ℝ) := by exact_mod_cast (show 0 < n.val by omega)
    have h : Tendsto (fun H : ℝ => (n.val : ℝ) * (Real.log n.val + H)) atTop atTop :=
      (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop hp
    exact tendsto_const_nhds.div_atTop h
  simpa only [F, tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (f := fun H (n : A) => w H n.val)
      (g := fun _ => (0 : ℝ)) ((ht.sharp le_rfl).1 A ha) hlim hdom)

theorem F_subset_le (ht : Root t) (hh : 0 ≤ h) (hb : Primitive B) (hs : A ⊆ B) :
    F h A ≤ F h B := by
  let e : A → B := fun n => ⟨n.val, hs n.property⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun a : B => a.val) h)
  exact Summable.tsum_le_tsum_of_inj e he
    (fun n _ => (w_pos hh (hb.1 _ n.property)).le) (fun _ => le_rfl)
    ((ht.sharp hh).1 _ (primitive_subset hb hs)) ((ht.sharp hh).1 _ hb)

theorem high_layer (ht : Root t) (hh : 0 ≤ h) (hc : c < 1) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ c < F h (layer k) := by
  by_contra hn
  obtain ⟨d, hd, hd'⟩ := exists_between (max_lt zero_lt_one hc)
  obtain ⟨hd₀, hcd⟩ := max_lt_iff.mp hd
  have hlow : ∀ᶠ H : ℝ in atTop, ∀ k ∈ Icc 1 K, F H (layer k) < d := by
    rw [eventually_all_finset]
    intro k hk
    exact (F_tendsto_zero ht (layer_primitive (mem_Icc.mp hk).1)).eventually (gt_mem_nhds hd₀)
  obtain ⟨H, hH, hlow'⟩ := ((eventually_ge_atTop h).and hlow).exists
  have hH₀ := hh.trans hH
  refine hd'.not_ge (lower_one_of_ceiling hH₀ ?_)
  intro k hk S hs
  have hp := layer_primitive hk
  have hsub : (S : Set ℕ) ⊆ layer k := fun _ h => hs _ h
  have hb := F_subset_le ht hH₀ hp hsub
  unfold F at hb
  rw [Finset.tsum_subtype'] at hb
  apply le_trans hb
  rcases le_or_gt k K with hK | hK
  · exact (hlow' k (mem_Icc.mpr ⟨hk, hK⟩)).le
  have htop : F h (layer k) ≤ c := le_of_not_gt (fun h => hn ⟨k,hK,h⟩)
  apply le_trans _ (htop.trans hcd.le)
  exact Summable.tsum_le_tsum (fun n => w_anti hh hH (hp.1 _ n.property))
    ((ht.sharp hH₀).1 _ hp) ((ht.sharp hh).1 _ hp)

/-- Above the crossing, arbitrarily high layers strictly beat the primes. -/
theorem high_layer_beats (ht : Root t) (hh : t < h) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ piSum h < F h (layer k) := by
  have hh₀ := ht.nonneg.trans hh.le
  exact high_layer ht hh₀ ((prime_strict ht.nonneg hh₀ hh).trans_eq ht.eq) K

end Farhi
end
end PartFarhiHighLayers

/-! ## FarhiTail -/
section PartFarhiTail
/-!
# Sharp lower bounds above arbitrary cutoffs

Apply the universal lower bound at a much larger shift. The finitely
many terms below the cutoff tend to zero as the shift grows, and each
remaining term is at most its value at the original shift.
-/

noncomputable section
open Finset Filter Topology

namespace Farhi

private theorem low_vanishes (X : ℕ) :
    Tendsto (fun H : ℝ => ∑ n ∈ Ico 2 X, w H n) atTop (𝓝 0) := by
  have hterm (n : ℕ) (hn : n ∈ Ico 2 X) :
      Tendsto (fun H : ℝ => w H n) atTop (𝓝 0) := by
    have hn2 := (Finset.mem_Ico.mp hn).1
    have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have he : Tendsto (fun H : ℝ => (n:ℝ)*(Real.log n + H)) atTop atTop :=
      (tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop hp
    exact tendsto_const_nhds.div_atTop he
  simpa using tendsto_finset_sum (Ico 2 X) hterm

/-- Above any threshold, finite primitive sets have translated sums exceeding
any prescribed number strictly below one. -/
theorem high_challenger {h c : ℝ} (hh : 0 ≤ h) (hc : c < 1) (X : ℕ) :
    ∃ S : Finset ℕ, Primitive ↑S ∧ (∀ n ∈ S, X ≤ n) ∧ c < ∑ n ∈ S, w h n := by
  by_contra hn
  obtain ⟨H, hH, hlow⟩ := ((eventually_ge_atTop h).and
    ((low_vanishes X).eventually (gt_mem_nhds (sub_pos.mpr hc)))).exists
  have hH₀ := hh.trans hH
  let M := c + ∑ n ∈ Ico 2 X, w H n
  have hM : M < 1 := by
    change (∑ n ∈ Ico 2 X, w H n) < 1 - c at hlow
    unfold M
    linarith
  refine hM.not_ge (lower_one hH₀ ?_)
  intro A hA
  apply finite_to_infinite hA (fun n hn => (w_pos hH₀ hn).le)
  intro S hS
  let T := S.filter fun n => X ≤ n
  let L := S.filter fun n => ¬ X ≤ n
  have hT : Primitive ↑T := primitive_subset hA (fun _ hm => hS (Finset.mem_filter.mp hm).1)
  have hhigh : (∑ n ∈ T, w h n) ≤ c :=
    le_of_not_gt (fun ht => hn ⟨T, hT, fun _ hm => (Finset.mem_filter.mp hm).2, ht⟩)
  have hlo : L ⊆ Ico 2 X := by
    intro n h
    obtain ⟨hnS, hnX⟩ := Finset.mem_filter.mp h
    exact Finset.mem_Ico.mpr ⟨hA.1 n (hS hnS), not_le.mp hnX⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => X ≤ n)]
  exact add_le_add
    ((Finset.sum_le_sum (s := T) fun n h => w_anti hh hH (hT.1 n h)).trans hhigh)
    (Finset.sum_le_sum_of_subset_of_nonneg hlo
      fun _ hm _ => (w_pos hH₀ (Finset.mem_Ico.mp hm).1).le)

/-- A finite challenger can approach one strictly from below. At a large
enough cutoff, no single summand can overshoot the prescribed interval. -/
theorem high_challenger_below {h c : ℝ} (hh : 0 ≤ h) (hc : c < 1) (X : ℕ) :
    ∃ S : Finset ℕ, Primitive ↑S ∧ (∀ n ∈ S, X ≤ n) ∧
      c < (∑ n ∈ S, w h n) ∧ (∑ n ∈ S, w h n) < 1 := by
  rcases lt_or_ge c 0 with hc₀ | hc₀
  · exact ⟨∅, by simp [Primitive], by simp, by simpa using hc₀, by simp⟩
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hgap : 0 < 1 - c := sub_pos.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((1 - c) * Real.log 2))
  have hsmall (n : ℕ) (hn : 2 ≤ n) (hn' : N ≤ n) : w h n < 1 - c := by
    have h₁ := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn')
    have h₂ := (div_lt_iff₀ (by positivity)).mp h₁
    have h₃ : Real.log 2 ≤ Real.log n + h :=
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn)).trans (le_add_of_nonneg_right hh)
    have hp := log_pos hn
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold w
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ < (n:ℝ) * ((1 - c) * Real.log 2) := h₂
      _ ≤ (n:ℝ) * ((1 - c) * (Real.log n + h)) := by gcongr
      _ = _ := by ring
  obtain ⟨A, hA, ha, hw⟩ := high_challenger hh hc (max X N)
  let T := A.powerset.filter fun S : Finset ℕ => c < ∑ n ∈ S, w h n
  have hAT : A ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hw⟩
  obtain ⟨S, hS, hs⟩ := Finset.exists_min_image T Finset.card ⟨A, hAT⟩
  obtain ⟨hsub, hgt⟩ := Finset.mem_filter.mp hS
  have hSA := Finset.mem_powerset.mp hsub
  have hne : S.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty] at hgt
    exact hc₀.not_gt hgt
  obtain ⟨n, hn⟩ := hne
  have hremove : (∑ m ∈ S.erase n, w h m) ≤ c := by
    by_contra! h
    have hmem : S.erase n ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hSA), h⟩
    exact (Finset.card_erase_lt_of_mem hn).not_ge (hs _ hmem)
  refine ⟨S, primitive_subset hA hSA, fun m hm => le_trans (le_max_left _ _) (ha m (hSA hm)),
    hgt, ?_⟩
  have hlast := hsmall n (hA.1 n (hSA hn)) (le_trans (le_max_right _ _) (ha n (hSA hn)))
  rw [← Finset.sum_erase_add _ _ hn]
  linarith only [hlast, hremove]

end Farhi
end
end PartFarhiTail

/-! ## FarhiDistance -/
section PartFarhiDistance
/-!
# Distance from the primes and the best possible stability constant

The weighted symmetric difference is additive over the missing primes
and extra composites. High homogeneous layers are disjoint from the
primes, and their weights exceed every fixed number below one. They
force the stated upper bound on any uniform stability constant.
-/

noncomputable section
namespace Farhi

def distanceSum (h : ℝ) (A : Set ℕ) : ℝ := F h ((primes \ A) ∪ (A \ primes))

def stabilityValues (h : ℝ) : Set ℝ :=
  {v | ∃ A : Set ℕ, Primitive A ∧ A ≠ primes ∧ (piSum h - F h A) / distanceSum h A = v}

variable {t h : ℝ} {A B : Set ℕ}

theorem weight_union (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (hb : Primitive B)
    (hd : Disjoint A B) : F h (A ∪ B) = F h A + F h B :=
  Summable.tsum_union_disjoint (f := w h) hd ((ht.sharp hh).1 _ ha) ((ht.sharp hh).1 _ hb)

theorem weight_split (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (B : Set ℕ) :
    F h A = F h (A \ B) + F h (A ∩ B) := by
  have h := weight_union ht hh (primitive_subset ha (Set.diff_subset (t := B)))
    (primitive_subset ha Set.inter_subset_left) Set.disjoint_sdiff_inter
  rwa [Set.diff_union_inter] at h

theorem dist_split (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) :
    distanceSum h A = F h (primes \ A) + F h (A \ primes) := by
  apply weight_union ht hh (primitive_subset primes_primitive Set.diff_subset)
    (primitive_subset ha Set.diff_subset)
  exact Set.disjoint_left.mpr (fun _ hp hA => hp.2 hA.1)

theorem prime_split (ht : Root t) (hh : 0 ≤ h) (_ha : Primitive A) :
    piSum h = F h (primes \ A) + F h (primes ∩ A) :=
  weight_split ht hh primes_primitive A

theorem gap_split (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) :
    piSum h - F h A = F h (primes \ A) - F h (A \ primes) := by
  have hA := weight_split ht hh ha primes
  rw [Set.inter_comm] at hA
  linarith only [prime_split ht hh ha, hA]

theorem weight_nonneg (hh : 0 ≤ h) (ha : Primitive A) : 0 ≤ F h A :=
  tsum_nonneg fun n => (w_pos hh (ha.1 _ n.property)).le

theorem weight_pos (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (hne : A.Nonempty) :
    0 < F h A := by
  obtain ⟨n,hn⟩ := hne
  exact (w_pos hh (ha.1 n hn)).trans_le
    (((ht.sharp hh).1 _ ha).le_tsum ⟨n,hn⟩ (fun a _ => (w_pos hh (ha.1 _ a.property)).le))

theorem dist_pos (ht : Root t) (hh : 0 ≤ h) (ha : Primitive A) (hne : A ≠ primes) :
    0 < distanceSum h A := by
  rw [dist_split ht hh ha]
  have hmiss : Primitive (primes \ A) := primitive_subset primes_primitive Set.diff_subset
  have hextra : Primitive (A \ primes) := primitive_subset ha Set.diff_subset
  by_cases hs : A ⊆ primes
  · obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp
      (fun hs' => hne (Set.Subset.antisymm hs hs'))
    exact add_pos_of_pos_of_nonneg (weight_pos ht hh hmiss ⟨p,hp,hp'⟩)
      (weight_nonneg hh hextra)
  · obtain ⟨n,hn,hn'⟩ := Set.not_subset.mp hs
    exact add_pos_of_nonneg_of_pos (weight_nonneg hh hmiss)
      (weight_pos ht hh hextra ⟨n,hn,hn'⟩)

theorem stability_le (ht : Root t) (hh : 0 ≤ h) {k : ℝ}
    (hk : k ∈ lowerBounds (stabilityValues h)) :
    k ≤ (piSum h - 1) / (piSum h + 1) := by
  have hp : 0 < piSum h := weight_pos ht hh primes_primitive ⟨2, Nat.prime_two⟩
  by_contra! hlt
  have hk₁ : -1 < k := by
    refine lt_trans ?_ hlt
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hk₂ : 0 < 1 + k := by linarith
  have hc : (piSum h - k * piSum h) / (1 + k) < 1 := by
    rw [div_lt_iff₀ hk₂]
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  obtain ⟨m, hm, he⟩ := high_layer ht hh hc 1
  have ha := layer_primitive (zero_lt_one.trans hm)
  have hd := layer_disjoint hm
  have hne : layer m ≠ primes := by
    intro h
    exact Set.disjoint_left.mp hd (show 2 ∈ primes from Nat.prime_two) (h.symm ▸ Nat.prime_two)
  have hd' : distanceSum h (layer m) = piSum h + F h (layer m) := by
    rw [dist_split ht hh ha, sdiff_eq_left.mpr hd, sdiff_eq_left.mpr hd.symm]
    rfl
  have hb := hk (show (piSum h - F h (layer m)) / distanceSum h (layer m) ∈ stabilityValues h
    from ⟨layer m, ha, hne, rfl⟩)
  rw [le_div_iff₀ (dist_pos ht hh ha hne), hd'] at hb
  rw [div_lt_iff₀ hk₂] at he
  linarith only [hb, he]

end Farhi
end
end PartFarhiDistance

/-! ## FarhiLoss -/
section PartFarhiLoss
/-!
# Losses on the first two edges

Restrict the flow to a set of vertices closed under taking divisors.
This retains all incoming edges there. It counts the lost edges at the
primes exactly, and also bounds a composite antichain by the total mass
on its possible prime pairs.
-/

noncomputable section
open Finset
namespace Farhi
namespace Loss

def restrict (e : ℕ → ℕ → ℝ) (U : ℕ → Prop) [DecidablePred U] (m n : ℕ) :=
  if U n then e m n else 0

variable {e : ℕ → ℕ → ℝ} {r r' : ℕ → ℝ} {U : ℕ → Prop} [DecidablePred U]

theorem restricted_incoming {n : ℕ} (hn : U n) :
    incoming (restrict e U) n = incoming e n := by simp [restrict, incoming, hn]

theorem restricted_flow (flow : Flow e r)
    (hu : ∀ m n, 2 ≤ m → m ∣ n → m ≤ n → U n → U m)
    (hb : ∀ p : ℕ, p.Prime → ∀ S : Finset ℕ, (∀ n ∈ S, U n) → ∑ n ∈ S, e p n ≤ r' p) :
    Flow (restrict e U) r' := by
  constructor
  · intro m n
    unfold restrict
    split
    · exact flow.nonneg _ _
    · exact le_rfl
  · intro m n h
    exact flow.support _ _ (fun he => h (by simp [restrict, he]))
  · intro p hp S
    simp only [restrict, ← Finset.sum_filter]
    exact hb p hp _ fun _ hn => (Finset.mem_filter.mp hn).2
  · intro m hm hp S
    by_cases h : U m
    · rw [restricted_incoming h]
      simp only [restrict, ← Finset.sum_filter]
      exact flow.comp _ hm hp _
    have he : ∀ n, restrict e U m n = 0 := by
      intro n
      unfold restrict
      split
      · rename_i hn
        by_contra hne
        obtain ⟨_, hd, hlt⟩ := flow.support m n hne
        exact h (hu m n hm hd hlt.le hn)
      · rfl
    rw [Finset.sum_eq_zero (fun n _ => he n)]
    simp [incoming, restrict, h]

theorem source_nonneg (flow : Flow e r) {p : ℕ} (hp : p.Prime) : 0 ≤ r p := by
  simpa using flow.prime p hp ∅

theorem cap_nonneg (flow : Flow e r) (n : ℕ) : 0 ≤ capacity e r n := by
  unfold capacity
  split
  · exact source_nonneg flow (by assumption)
  · exact Finset.sum_nonneg fun m _ => flow.nonneg m n

def blocked (e : ℕ → ℕ → ℝ) (P : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ p ∈ P, e q (q*p)

private theorem image_sum {p : ℕ} (hp : p.Prime) (Q : Finset ℕ) :
    (∑ n ∈ Q.image (fun q => p*q), e p n) = blocked e Q p := by
  apply Finset.sum_image
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hp.pos h

theorem reduced_source (flow : Flow e r) (P Q : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (S : Finset ℕ) (hs : ∀ n ∈ S, ∀ q ∈ P, ¬ q ∣ n) :
    ∑ n ∈ S, e p n ≤ r p - (if p ∈ Q then blocked e P p else 0) := by
  by_cases h : p ∈ Q
  · rw [if_pos h, le_sub_iff_add_le, ← image_sum hp]
    have hd : Disjoint S (P.image fun q => p*q) := by
      refine Finset.disjoint_left.mpr fun n hn hn' => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn'
      exact hs _ hn _ hq (dvd_mul_left _ _)
    rw [← Finset.sum_union hd]
    exact flow.prime p hp _
  rw [if_neg h, sub_zero]
  exact flow.prime p hp _

private theorem reduced_sum (flow : Flow e r) (P Q : Finset ℕ)
    {D : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) :
    (∑ p ∈ D, (r p - (if p ∈ Q then blocked e P p else 0))) + (∑ q ∈ Q, blocked e P q)
      ≤ ∑ p ∈ D ∪ Q, r p := by
  let f (p : ℕ) := r p - (if p ∈ Q then blocked e P p else 0)
  have hsub : (∑ p ∈ D, f p) ≤ ∑ p ∈ D ∪ Q, f p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p hp hn => ?_
    have hp' := hq p ((Finset.mem_union.mp hp).resolve_left hn)
    simpa only [Finset.sum_empty] using reduced_source flow P Q hp' ∅ (by simp)
  have hf : (D ∪ Q).filter (fun p => p ∈ Q) = Q := by ext; simp; exact Or.inr
  apply le_trans (add_le_add_left hsub _)
  unfold f
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hf, sub_add_cancel]

theorem finite_loss (flow : Flow e r) {A : Set ℕ} (ha : Primitive A)
    {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ q ∉ A)
    {S : Finset ℕ} (hs : (↑S : Set ℕ) ⊆ A) :
    (∑ n ∈ S, capacity e r n) + (∑ q ∈ Q, blocked e P q) ≤
      ∑ p ∈ (down S).filter Nat.Prime ∪ Q, r p := by
  let allowed (n : ℕ) := ∀ p ∈ P, ¬ p ∣ n
  let r₀ (p : ℕ) := r p - (if p ∈ Q then blocked e P p else 0)
  have hdown : ∀ m n, 2 ≤ m → m ∣ n → m ≤ n → allowed n → allowed m :=
    fun _ _ _ hd _ hn p h hp' => hn p h (hp'.trans hd)
  have hf : Flow (restrict e allowed) r₀ :=
    restricted_flow flow hdown fun _ hp' => reduced_source flow P Q hp'
  have he (n : ℕ) (hn : n ∈ S) : capacity e r n = capacity (restrict e allowed) r₀ n := by
    by_cases hpr : Nat.Prime n
    · have hne : n ∉ Q := fun h => (hq n h).2 (hs hn)
      simp [capacity, hpr, r₀, hne]
    have ha' : allowed n := by
      intro p hp' hd
      have heq := ha.2 p (hp p hp').2 n (hs hn) hd
      exact hpr (heq ▸ (hp p hp').1)
    simp only [capacity, if_neg hpr, restricted_incoming ha']
  have hcut := hf.cut (primitive_subset ha hs) (R := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  simp only [one_mul] at hcut
  rw [Finset.sum_congr (s₂ := S) rfl he]
  exact le_trans (add_le_add_left hcut _)
    (reduced_sum flow P Q (fun q h => (hq q h).1))

end Loss

/-- Every edge from an omitted prime to its product with a present prime
is unavailable. The indicated deficit holds simultaneously for all pairs. -/
theorem loss_cut {t : ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e (w t)) (ht : 0 ≤ t)
    {A : Set ℕ} (ha : Primitive A) {P Q : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∈ A) (hq : ∀ q ∈ Q, Nat.Prime q ∧ q ∉ A) :
    Summable (fun n : A => capacity e (w t) n.val) ∧
    (∑' n : A, capacity e (w t) n.val) + (∑ q ∈ Q, ∑ p ∈ P, e q (q*p)) ≤ piSum t := by
  have hb (S : Finset ℕ) (hs : (S : Set ℕ) ⊆ A) :
      ∑ n ∈ S, capacity e (w t) n ≤ piSum t - ∑ q ∈ Q, Loss.blocked e P q := by
    rw [le_sub_iff_add_le]
    refine (Loss.finite_loss flow ha hp hq hs).trans (prime_finite_le ht ?_)
    intro p h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact (hq _ h).1
  obtain ⟨hs, h⟩ := finite_to_infinite ha (fun n _ => Loss.cap_nonneg flow n) hb
  exact ⟨hs, le_sub_iff_add_le.mp h⟩

/-- With prime-step edges, all the weight of a primitive composite set
passes through products of two primes drawn from its prime divisors. -/
theorem pair_cut {r : ℕ → ℝ} {e : ℕ → ℕ → ℝ} (flow : Flow e r)
    (hstep : ∀ m n, e m n ≠ 0 → ∃ p : ℕ, p.Prime ∧ n = m*p)
    {S Q : Finset ℕ} (ha : Primitive ↑S) (hc : ∀ n ∈ S, ¬ Nat.Prime n)
    (hQ : ∀ p ∈ (down S).filter Nat.Prime, p ∈ Q) :
    (∑ n ∈ S, incoming e n) ≤ ∑ p ∈ Q, ∑ q ∈ Q, e p (p*q) := by
  have hdown : ∀ m n, 2 ≤ m → m ∣ n → m ≤ n → n ∈ down S → m ∈ down S := by
    intro m n hm hd hmn hn
    obtain ⟨_, a, ha', hna, hna'⟩ := mem_down.mp hn
    exact mem_down.mpr ⟨hm, a, ha', hmn.trans hna, hd.trans hna'⟩
  let r' (p : ℕ) := Loss.blocked e Q p
  have hf : Flow (Loss.restrict e (fun n => n ∈ down S)) r' := by
    refine Loss.restricted_flow flow hdown fun p hp T hT => ?_
    change _ ≤ Loss.blocked e Q p
    rw [← Loss.image_sum hp]
    let B := T.filter fun n => e p n ≠ 0
    have he : (∑ n ∈ B, e p n) = ∑ n ∈ T, e p n := by
      exact Finset.sum_subset (Finset.filter_subset _ _)
        fun n hn hn' => by_contra fun h => hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
    have hsub : B ⊆ Q.image (fun q => p*q) := by
      intro n hn
      obtain ⟨hnT, he⟩ := Finset.mem_filter.mp hn
      obtain ⟨q, hq, rfl⟩ := hstep p n he
      have hd := hdown _ _ hq.two_le (dvd_mul_left q p)
        (Nat.le_mul_of_pos_left q hp.pos) (hT _ hnT)
      exact Finset.mem_image.mpr ⟨q, hQ q (Finset.mem_filter.mpr ⟨hd, hq⟩), rfl⟩
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => flow.nonneg _ _)
  have hcut := hf.cut ha (R := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  simp only [one_mul] at hcut
  apply le_trans _ (le_trans hcut
    (Finset.sum_le_sum_of_subset_of_nonneg (show (down S).filter Nat.Prime ⊆ Q from fun {_} => hQ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => flow.nonneg _ _)))
  refine Finset.sum_le_sum fun n hn => ?_
  have hd : n ∈ down S := mem_down.mpr ⟨ha.1 _ hn, n, hn, le_rfl, dvd_rfl⟩
  rw [capacity, if_neg (hc _ hn), Loss.restricted_incoming (U := fun n => n ∈ down S) hd]

end Farhi
end
end PartFarhiLoss

/-! ## FarhiSemiprime -/
section PartFarhiSemiprime
/-!
# A uniform estimate for the two edges into a large semiprime

The normalizing factor is at most `exp t - 1`. This gives an elementary
Laplace bound with leading constant one, without an asymptotic expansion.
When the primes coincide the factorization exponent supplies the second
copy of the logarithm.
-/

noncomputable section
namespace Farhi.Kernel
open Transform

variable {p q' : ℕ} {t s : ℝ}

theorem Z_le_exp_sub (ht : 0 < t) : Z t ≤ Real.exp t - 1 := by
  have hx : 0 < x t := Real.exp_pos _
  have hx1 : x t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxe : x t * Real.exp t = 1 := by rw [x, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf : 0 ≤ 1 - x t / 2 := by linarith
  have hu : 1 / oddZ t ≤ 1 - (x t)^2 := (inv_le_U ht).trans
    (sub_le_self _ (by positivity))
  have h2 : 0 ≤ 1 - (x t)^2 := by nlinarith
  have hu' : Z t ≤ (1 - x t / 2) * (1 - (x t)^2) := by
    rw [Z_eq ht, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hu hhalf
  apply le_of_mul_le_mul_left _ hx
  rw [mul_sub, hxe, mul_one]
  calc
    _ ≤ x t * ((1 - x t / 2) * (1 - (x t)^2)) := mul_le_mul_of_nonneg_left hu' hx.le
    _ ≤ 1 / 2 * (1 - (x t)^2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1 - x t)]) h2
    _ ≤ _ := by nlinarith [sq_nonneg (1 - x t)]

theorem rate_large (hp : p.Prime) (hp2 : 2 < p) (hb : 1000 ≤ Real.log p) (ht : 0 < t) :
    primeRate p t ≤ 1.001 * Real.log p := by
  have hx : x t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [(primeRate_bounds hp hp2 ht).2]

theorem scaled_density (hp : p.Prime) (hp2 : 2 < p) (hq2 : 2 < q') (t : ℝ) :
    (p : ℝ) * q' * density Z p q' t =
      decay (Real.log p + Real.log q') t * Z t *
        (((p.factorization q' : ℝ) + 1) * primeRate q' t) := by
  have hdecay : decay (Real.log p + Real.log q') t =
      decay (Real.log p) t * decay (Real.log q') t := by
    unfold decay
    rw [← Real.exp_add]
    congr 1
    ring
  have hmass : mass Z p t = Z t * q p t := by rw [mass, score_prime hp, q]
  rw [density, hmass, hdecay, ← q_log hp2, ← q_log hq2,
    show rate q' = Real.log q' from if_neg (by omega)]
  unfold primeRate
  ring

def pairDensity (p q' : ℕ) (t : ℝ) :=
  density Z p q' t + if p = q' then 0 else density Z q' p t

def pairEdge (p q' : ℕ) := E p (p*q') + if p = q' then 0 else E q' (q'*p)

theorem pair_integral (hp : p.Prime) (hq : q'.Prime) : Integral (pairDensity p q') (pairEdge p q') := by
  have hf : Integral (density Z p q') (cost Z p q') :=
    ⟨density_integrable hp.pos hq, rfl⟩
  have hg : Integral (density Z q' p) (cost Z q' p) :=
    ⟨density_integrable hq.pos hp, rfl⟩
  rw [pairEdge, E_mul hp.two_le hq, E_mul hq.two_le hp]
  by_cases he : p = q'
  · refine hf.congr (fun t => ?_) ?_ <;> simp [pairDensity, he]
  refine (hf.add hg).congr (fun t => ?_) ?_ <;> simp [pairDensity, he]

theorem scaled_pair (hp : p.Prime) (hp2 : 2 < p) (hq : q'.Prime) (hq2 : 2 < q') (t : ℝ) :
    (p : ℝ) * q' * pairDensity p q' t =
      decay (Real.log p + Real.log q') t * Z t * (primeRate p t + primeRate q' t) := by
  rw [pairDensity]
  by_cases he : p = q'
  · subst q'
    rw [if_pos rfl, add_zero, scaled_density hp hp2 hp2, hp.factorization_self, Nat.cast_one]
    ring
  have hval : p.factorization q' = 0 := by simp [hp.factorization, he]
  have hval' : q'.factorization p = 0 := by simp [hq.factorization, Ne.symm he]
  rw [if_neg he, mul_add, scaled_density hp hp2 hq2, mul_comm (p : ℝ) (q' : ℝ),
    scaled_density hq hq2 hp2, hval, hval', add_comm (Real.log q') (Real.log p)]
  simp only [Nat.cast_zero, zero_add, one_mul]
  ring

theorem pair_bound (hp : p.Prime) (hp2 : 2 < p) (hq : q'.Prime) (hq2 : 2 < q')
    (hbp : 1000 ≤ Real.log p) (hbq : 1000 ≤ Real.log q') (ht : 0 < t) :
    (p : ℝ) * q' * pairDensity p q' t ≤
      1.001 * (Real.log p + Real.log q') *
        (decay (Real.log p + Real.log q' - 1) t - decay (Real.log p + Real.log q') t) := by
  have he (s : ℝ) : decay (s - 1) t - decay s t = decay s t * (Real.exp t - 1) := by
    rw [mul_sub, mul_one]
    unfold decay
    rw [← Real.exp_add, show -(s - 1) * t = -s * t + t by ring]
  rw [scaled_pair hp hp2 hq hq2, he, mul_comm (1.001 * _)]
  have hr : primeRate p t + primeRate q' t ≤ 1.001 * (Real.log p + Real.log q') := by
    rw [mul_add]
    exact add_le_add (rate_large hp hp2 hbp ht) (rate_large hq hq2 hbq ht)
  have hpos : 0 ≤ 1.001 * (Real.log p + Real.log q') := by linarith
  exact (mul_le_mul_of_nonneg_left hr (mul_nonneg (Real.exp_pos _).le (Z_nonneg ht.le))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Z_le_exp_sub ht)
      (Real.exp_pos _).le) hpos)

theorem pair_majorant (hs : 2000 ≤ s) :
    Integral (fun t => 1.001 * s * (decay (s - 1) t - decay s t)) (1.001 / (s - 1)) := by
  have hd (u : ℝ) (hu : 0 < u) : Integral (decay u) (1/u) := by
    refine (decay_integral hu 0).congr (fun t => ?_) ?_ <;> simp
  have h : 0 < s - 1 := by linarith
  have h' : 0 < s := by linarith
  refine (((hd (s-1) h).sub (hd s h')).scale (1.001 * s)).congr (fun _ => rfl) ?_
  field_simp
  ring

theorem pair_edge_bound (hp : p.Prime) (hp2 : 2 < p) (hq : q'.Prime) (hq2 : 2 < q')
    (hbp : 1000 ≤ Real.log p) (hbq : 1000 ≤ Real.log q') :
    (p : ℝ) * q' * pairEdge p q' ≤ 1.001 / (Real.log p + Real.log q' - 1) := by
  have h := (pair_integral hp hq).scale ((p : ℝ) * q')
  exact h.le (pair_majorant (by linarith)) (fun _ ht => pair_bound hp hp2 hq hq2 hbp hbq ht)

end Farhi.Kernel
end
end PartFarhiSemiprime

/-! ## FarhiChebyshevTail -/
section PartFarhiChebyshevTail
/-!
# A finite weighted prime tail

Use the elementary Chebyshev estimate from the bound on the primorial.
Represent the weight at `q` as a tail integral of `K`, so that summation
over primes first inserts the Chebyshev function. The antiderivative
of the resulting majorant is a logarithm. The limiting constant
`log 4 * log 2` is strictly below one.
-/

noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace Farhi
namespace ChebyshevTail

variable {s x a : ℝ} {p : ℕ}

/-- An elementary estimate for any finite subset of the primes up to `x`. -/
theorem cutoff (hx : 0 ≤ x) (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q ∧ (q : ℝ) ≤ x) :
    ∑ q ∈ Q, Real.log q ≤ Real.log 4 * x := by
  let T := (range (⌊x⌋₊ + 1)).filter Nat.Prime
  have hsub : Q ⊆ T := by
    intro q h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_floor_iff hx).mpr (hq q h).2)), (hq q h).1⟩
  have hprime : ∀ q ∈ T, Nat.Prime q := fun _ h => (mem_filter.mp h).2
  calc
    _ ≤ ∑ q ∈ T, Real.log q :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ =>
        Real.log_nonneg (by exact_mod_cast (hprime q hq).one_le))
    _ = Real.log (primorial ⌊x⌋₊) := by
      unfold primorial
      rw [Nat.cast_prod, Real.log_prod (by
        intro q hq
        exact_mod_cast (hprime q hq).ne_zero)]
    _ ≤ Real.log ((4 : ℝ) ^ ⌊x⌋₊) :=
      Real.log_le_log (by exact_mod_cast primorial_pos _) (by exact_mod_cast primorial_le_four_pow _)
    _ ≤ _ := by
      rw [Real.log_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Real.log_nonneg (by norm_num))

def H (s x : ℝ) := Real.log (1 + s / Real.log x)
def D (s x : ℝ) := s / Real.log x / (s + Real.log x) / x
def K (s x : ℝ) := D s x / x * (1 + 1 / Real.log x + 1 / (s + Real.log x))

theorem D_nonneg (hs : 0 < s) (hx : 1 < x) : 0 ≤ D s x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  unfold D
  positivity

theorem K_nonneg (hs : 0 < s) (hx : 1 < x) : 0 ≤ K s x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have hd := D_nonneg hs hx
  unfold K
  positivity

theorem H_deriv (hs : 0 < s) (hx : 1 < x) :
    HasDerivAt (fun y => -H s y) (D s x) x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have hdiv := (hasDerivAt_const x s).div (Real.hasDerivAt_log hx'.ne') h.ne'
  have hne : 1 + s / Real.log x ≠ 0 := by positivity
  convert ((hdiv.const_add 1).log hne).neg using 1
  unfold D
  simp only [Pi.div_apply]
  field_simp
  ring

theorem D_deriv (hs : 0 < s) (hx : 1 < x) :
    HasDerivAt (fun y => -D s y) (K s x) x := by
  have h := Real.log_pos hx
  have hx' : 0 < x := by linarith
  have hlog := Real.hasDerivAt_log hx'.ne'
  have hdiv := (hasDerivAt_const x s).div hlog h.ne'
  have hne : s + Real.log x ≠ 0 := by positivity
  convert (((hdiv.div (hlog.const_add s) hne).div (hasDerivAt_id' x) hx'.ne')).neg using 1
  unfold K D
  simp only [Pi.div_apply]
  field_simp
  ring

theorem H_limit (s : ℝ) : Tendsto (fun y => -H s y) atTop (𝓝 0) := by
  have h : Tendsto (fun x => s / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa [H] using ((h.const_add 1).log (by norm_num : (1:ℝ) + 0 ≠ 0)).neg

theorem D_limit (s : ℝ) : Tendsto (fun y => -D s y) atTop (𝓝 0) := by
  have h : Tendsto (fun x => s / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h' : Tendsto (fun x => s + Real.log x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
  simpa [D] using ((h.div_atTop h').div_atTop tendsto_id).neg

theorem D_integrable (hs : 0 < s) (ha : 1 < a) :
    IntegrableOn (D s) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx => H_deriv hs (ha.trans_le hx))
    (fun _ hx => D_nonneg hs (ha.trans hx)) (H_limit s)

theorem K_integrable (hs : 0 < s) (ha : 1 < a) :
    IntegrableOn (K s) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx => D_deriv hs (ha.trans_le hx))
    (fun _ hx => K_nonneg hs (ha.trans hx)) (D_limit s)

theorem D_integral (hs : 0 < s) (ha : 1 < a) :
    (∫ x in Set.Ioi a, D s x) = H s a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ hx => H_deriv hs (ha.trans_le hx))
    (D_integrable hs ha) (H_limit s)]
  simp

theorem K_integral (hs : 0 < s) (ha : 1 < a) :
    (∫ x in Set.Ioi a, K s x) = D s a := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun _ hx => D_deriv hs (ha.trans_le hx))
    (K_integrable hs ha) (D_limit s)]
  simp

theorem K_bound (hs : 200 ≤ s) (hx : 1 < x) (hl : s ≤ Real.log x) :
    x * K s x ≤ 1.01 * D s x := by
  have hx' : 0 < x := by linarith
  have hd := D_nonneg (show 0 < s by linarith) hx
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200)
    (hs.trans hl)
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200)
    (show 200 ≤ s + Real.log x by linarith)
  rw [K, ← mul_assoc, mul_div_cancel₀ _ hx'.ne', mul_comm (1.01:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) hd

end ChebyshevTail
end Farhi
end
end PartFarhiChebyshevTail

/-! ## FarhiPrimeTail -/
section PartFarhiPrimeTail
/-!
# Summation of the prime tail

Each weighted prime contribution is the integral of a function supported
above that prime. For a finite set, exchange sum and integral, use the
primorial estimate, and evaluate the last integral.
-/

noncomputable section
open Real Finset MeasureTheory
namespace Farhi
namespace ChebyshevTail

variable {p q : ℕ} {s x a : ℝ}

def contribution (s : ℝ) (q : ℕ) :=
  (Set.Ioi (q : ℝ)).indicator (fun x => Real.log q * K s x)

theorem contribution_integrable (hs : 0 < s) (hq : q.Prime) (a : ℝ) :
    IntegrableOn (contribution s q) (Set.Ioi a) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hi : IntegrableOn (fun x => Real.log q * K s x) (Set.Ioi (q : ℝ)) :=
    (K_integrable hs hq').const_mul _
  exact (hi.integrable_indicator measurableSet_Ioi).integrableOn

theorem contribution_integral (hs : 0 < s) (hq : q.Prime) (ha : a ≤ q) :
    (∫ x in Set.Ioi a, contribution s q x) = s / (q * (s + Real.log q)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlog := Real.log_pos hq'
  have hsub : Set.Ioi (q : ℝ) ⊆ Set.Ioi a := Set.Ioi_subset_Ioi ha
  unfold contribution
  rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub,
    integral_const_mul, K_integral hs hq']
  unfold D
  field_simp

theorem contribution_sum (hs : 200 ≤ s) (hx : 1 < x) (hl : s ≤ Real.log x)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) :
    ∑ q ∈ S, contribution s q x ≤ Real.log 4 * 1.01 * D s x := by
  let T := S.filter (fun q : ℕ => (q : ℝ) < x)
  have hT : ∀ q ∈ T, Nat.Prime q ∧ (q : ℝ) ≤ x := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    exact ⟨hS _ h1, h2.le⟩
  have hpos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    _ = (∑ q ∈ T, Real.log q) * K s x := by
      unfold T contribution
      rw [sum_mul, sum_filter]
      simp [Set.indicator]
    _ ≤ Real.log 4 * x * K s x :=
      mul_le_mul_of_nonneg_right (cutoff (by linarith) _ hT) (K_nonneg (by linarith) hx)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (K_bound hs hx hl) hpos

theorem finite_prime_tail (hp : p.Prime) (hbig : 200 ≤ Real.log p)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q ∧ p ≤ q) :
    ∑ q ∈ S, Real.log p / (q * (Real.log p + Real.log q)) ≤ (0.98 : ℝ) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs := Real.log_pos hp'
  have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => (hS q hq).1
  have hi : ∀ q ∈ S, IntegrableOn (contribution (Real.log p) q) (Set.Ioi (p : ℝ)) :=
    fun q hq => contribution_integrable hs (hS' _ hq) _
  have hh : H (Real.log p) p = Real.log 2 := by
    rw [H, div_self hs.ne', one_add_one_eq_two]
  calc
    _ = ∫ x in Set.Ioi (p : ℝ), ∑ q ∈ S, contribution (Real.log p) q x := by
      rw [integral_finset_sum S hi]
      refine sum_congr rfl fun q hq => ?_
      exact (contribution_integral hs (hS' _ hq) (by exact_mod_cast (hS q hq).2)).symm
    _ ≤ ∫ x in Set.Ioi (p : ℝ), Real.log 4 * 1.01 * D (Real.log p) x := by
      refine setIntegral_mono_on (integrable_finset_sum S hi)
        ((D_integrable hs hp').const_mul _) measurableSet_Ioi ?_
      intro x hx
      have hx' := Set.mem_Ioi.mp hx
      exact contribution_sum hbig (hp'.trans hx')
        (Real.log_le_log (zero_lt_one.trans hp') hx'.le) S hS'
    _ = Real.log 4 * 1.01 * Real.log 2 := by
      rw [integral_const_mul, D_integral hs hp', hh]
    _ ≤ _ := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end ChebyshevTail

/-- A weighted prime-tail bound strictly below one. -/
theorem primeTail : ∃ Y : ℕ, ∀ p ≥ Y, Nat.Prime p → ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ p ≤ q) →
      ∑ q ∈ S, Real.log p / (q * (Real.log p + Real.log q)) ≤ (0.98 : ℝ) := by
  obtain ⟨Y, hY⟩ := exists_nat_gt (Real.exp 200)
  refine ⟨Y, fun p hp hprime => ChebyshevTail.finite_prime_tail hprime ?_⟩
  have h := hY.trans_le (show (Y : ℝ) ≤ p by exact_mod_cast hp)
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr h |>.le

end Farhi
end
end PartFarhiPrimeTail

/-! ## FarhiSemiprimeTail -/
section PartFarhiSemiprimeTail
/-!
# The semiprime mass over a rough set

For a sufficiently large prime `p`, assign to it the two edges into
each `p * q` with `q ≥ p`, counting squares only once. The total is
strictly below the translated prime weight, uniformly in the finite
set of primes `q`.
-/

noncomputable section
open Finset
namespace Farhi

theorem pair_le_weight {p q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hpq : p ≤ q) (hbp : 1000 ≤ Real.log p) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.90) :
    Kernel.pairEdge p q ≤ 1.005 * w t p * (Real.log p / (q * (Real.log p + Real.log q))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hbq : 1000 ≤ Real.log q := hbp.trans (Real.log_le_log hp' (by exact_mod_cast hpq))
  have hs : 0 < Real.log p + Real.log q := by linarith
  have hs' : 0 < Real.log p + Real.log q - 1 := by linarith
  have hw : 0 < Real.log p + t := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos hp' hq')
  calc
    _ ≤ 1.001 / (Real.log p + Real.log q - 1) :=
      Kernel.pair_edge_bound hp hp2 hq (hp2.trans_le hpq) hbp hbq
    _ ≤ 1.002 / (Real.log p + Real.log q) := by
      rw [div_le_div_iff₀ hs' hs]
      linarith
    _ ≤ _ := by
      unfold w
      field_simp
      linarith

theorem semiprimeTail : ∃ Y : ℕ, ∀ p ≥ Y, Nat.Prime p → ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ p ≤ q) → ∀ t : ℝ, 0 ≤ t → t ≤ 0.90 →
      ∑ q ∈ S, (Kernel.E p (p*q) + (if p = q then 0 else Kernel.E q (q*p))) ≤
        (0.99 : ℝ) * w t p := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1000)
  refine ⟨max 3 N, ?_⟩
  intro p hp hprime S hS t ht ht'
  have hp2 : 2 < p := by omega
  have hbp : 1000 ≤ Real.log p := by
    have h := hN.trans_le (show (N : ℝ) ≤ p by exact_mod_cast (by omega : N ≤ p))
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast hprime.pos)).mpr h).le
  have hs := ChebyshevTail.finite_prime_tail hprime (by linarith) S hS
  have hw := w_pos ht hprime.two_le
  calc
    _ ≤ ∑ q ∈ S, 1.005 * w t p * (Real.log p / (q * (Real.log p + Real.log q))) :=
      sum_le_sum fun q hq =>
        pair_le_weight hprime hp2 (hS q hq).1 (hS q hq).2 hbp ht ht'
    _ ≤ 1.005 * w t p * 0.98 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by linarith

end Farhi
end
end PartFarhiSemiprimeTail

/-! ## FarhiRough -/
section PartFarhiRough
/-! A uniform bound when all missing primes are large.
The factor 0.995 is sufficient for the stability theorem. -/

noncomputable section
namespace Farhi
open Finset

/-- Combine opposite orientations, keeping the diagonal exactly once. -/
theorem sort_pairs (Q : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ Q, ∑ q ∈ Q, f p q =
    ∑ p ∈ Q, ∑ q ∈ Q with p ≤ q, (f p q + if p = q then 0 else f q p) := by
  have aux (p q : ℕ) : (if p ≤ q then f p q + (if p = q then 0 else f q p) else 0)
      = (if p ≤ q then f p q else 0) + if p < q then f q p else 0 := by
    rcases lt_trichotomy p q with h|h|h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.not_ge, h.not_gt]
  simp_rw [Finset.sum_filter, aux, sum_add_distrib]
  rw [sum_comm (f := fun p q => if p < q then f q p else 0), ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => by by_cases h : p ≤ q <;> simp [h]

theorem finite_weight_le {h : ℝ} (hh : 0 ≤ h) {A : Set ℕ} (ha : Primitive A)
    (hs : Summable (fun n : A => w h n.val))
    {Q : Finset ℕ} (hQ : (Q : Set ℕ) ⊆ A) : ∑ p ∈ Q, w h p ≤ F h A := by
  let f : Q ↪ A := ⟨fun n => ⟨n.val, hQ n.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun p : A => p.val) he)⟩
  have hb := hs.sum_le_tsum (Q.attach.map f)
    (fun p _ => (w_pos hh (ha.1 p p.property)).le)
  rw [sum_map] at hb
  simpa only [f, Function.Embedding.coeFn_mk, Finset.sum_attach] using hb

private theorem large_weight {n : ℕ} (hn : 2 ≤ n) (hl : 1000 ≤ Real.log n)
    (hc : ¬ n.Prime) {h : ℝ} (hh : 0 ≤ h) : w h n ≤ 1.005 * incoming Kernel.E n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl' := log_pos hn
  have hle : w 0 n ≤ 1.005 * w 0.78 n := by
    unfold w
    rw [add_zero, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl hp.le, hp]
  exact (w_anti le_rfl hh hn).trans (hle.trans
    (mul_le_mul_of_nonneg_left (Kernel.composite n hn hc).le (by norm_num)))

theorem nonneg_F {h : ℝ} (hh : 0 ≤ h) {A : Set ℕ} (ha : Primitive A) : 0 ≤ F h A :=
  tsum_nonneg fun n : A => (w_pos hh (ha.1 n n.property)).le

theorem below_primes (A : Set ℕ) : Primitive (primes \ A) :=
  primitive_subset primes_primitive Set.diff_subset

theorem comps_prim {A : Set ℕ} (ha : Primitive A) : Primitive (A \ primes) :=
  primitive_subset ha Set.diff_subset

/-- Missing primes are large enough that the total mass in pair edges
is bounded by a constant strictly smaller than one times their cost. -/
theorem large_missing {t : ℝ} (ht : Root t) :
    ∃ Y : ℕ, ∀ A : Set ℕ, Primitive A → (∀ p ∈ primes \ A, Y ≤ p) →
      ∀ h : ℝ, 0 ≤ h → F h (A \ primes) ≤ 0.995 * F t (primes \ A) := by
  obtain ⟨L, hL⟩ := semiprimeTail
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1000)
  let Y := max 3 (max L N)
  refine ⟨Y, ?_⟩
  intro A ha hlarge h hh
  have hm := below_primes A
  have hmn := nonneg_F ht.nonneg hm
  have hbn := comps_prim ha
  suffices hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A \ primes →
      ∑ n ∈ S, w h n ≤ 0.995 * F t (primes \ A) from
    (finite_to_infinite hbn (fun _ hn => (w_pos hh hn).le) hb).2
  intro S hS
  have hprim := primitive_subset hbn hS
  have hc : ∀ n ∈ S, ¬Nat.Prime n := fun n hn => (hS hn).2
  let Q := (down S).filter Nat.Prime
  have hQ : (Q : Set ℕ) ⊆ primes \ A := by
    intro p hp
    obtain ⟨hd, hpr⟩ := mem_filter.mp hp
    obtain ⟨_, n, hn, _, hpn⟩ := mem_down.mp hd
    exact ⟨hpr, fun hpa => hc n hn (ha.2 p hpa n (hS hn).1 hpn ▸ hpr)⟩
  have hy : ∀ p ∈ Q, 2 < p ∧ L ≤ p ∧ N ≤ p := by
    intro p hp
    have h := hlarge p (hQ hp)
    unfold Y at h
    omega
  have hlog : ∀ n ∈ S, 1000 ≤ Real.log n := by
    intro n hn
    have hn' := hprim.1 n hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hpn := Nat.le_of_dvd (by omega : 0 < n) hd
    have hpQ : p ∈ Q := mem_filter.mpr
      ⟨mem_down.mpr ⟨hp.two_le, n, hn, hpn, hd⟩, hp⟩
    have hN' := (hy p hpQ).2.2.trans hpn
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)).mpr
      (hN.trans_le (by exact_mod_cast hN'))).le
  have hpQ : ∀ p ∈ Q, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hpair : ∑ p ∈ Q, ∑ q ∈ Q, Root.routed t p (p*q) ≤
      0.99 * ∑ p ∈ Q, w t p := by
    rw [sort_pairs Q (fun p q => Root.routed t p (p*q)), Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    let T := Q.filter fun q => p ≤ q
    have hT : ∀ q ∈ T, Nat.Prime q ∧ p ≤ q :=
      fun q hq => ⟨hpQ q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
    refine le_trans (le_of_eq (sum_congr (s₁ := T) rfl ?_))
      (hL p (hy p hp).2.1 (hpQ p hp) T hT t ht.nonneg ht.high.le)
    intro q hq
    have hq' := (mem_filter.mp hq).1
    rw [Root.routed_odd t (hpQ p hp) (hy p hp).1 (hy q hq').1,
      Root.routed_odd t (hpQ q hq') (hy q hq').1 (hy p hp).1]
  have hcut := pair_cut ht.routed_flow (fun _ _ => Root.routed_step t)
    (Q := Q) hprim hc (fun _ hp => hp)
  simp_rw [Root.routed_incoming] at hcut
  have hqle := finite_weight_le ht.nonneg hm ((ht.sharp ht.nonneg).1 _ hm) hQ
  calc
    _ ≤ ∑ n ∈ S, 1.005 * incoming Kernel.E n :=
      sum_le_sum fun n hn => large_weight (hprim.1 n hn) (hlog n hn) (hc n hn) hh
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [hcut, hpair, hqle, hmn]

end Farhi
end
end PartFarhiRough

/-! ## FarhiConsequences -/
section PartFarhiConsequences
/-! Consequences stated with the quantifiers on the homogeneous layers. -/
noncomputable section
open scoped ArithmeticFunction.Omega
namespace Farhi

/-- Farhi's proposed homogeneous maximizers all fail above the crossing.
Indeed, one can improve on any primitive set in this regime. -/
theorem farhi_conjecture_fails {h : ℝ} (hh : threshold < h) (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Set ℕ, Primitive A ∧ F h (layer k) < F h A :=
  no_maximizer hh (layer_primitive hk)

/-- Above the crossing we may beat the primes with arbitrarily high layers. -/
theorem layers_beat_primes {h : ℝ} (hh : threshold < h) (K : ℕ) :
    ∃ k : ℕ, K < k ∧ piSum h < F h (layer k) :=
  high_layer_beats threshold_spec hh K

/-- For sets consisting only of composites the upper bound 1 already holds
strictly starting at 0.78. -/
theorem composite_bound {h : ℝ} (hh : 0.78 ≤ h) {A : Set ℕ}
    (ha : Primitive A) (hc : ∀ n ∈ A, ¬Nat.Prime n) : F h A < 1 := by
  let f := Root.routed threshold
  let W := fun n : ℕ => capacity f (w threshold) n
  have hm := threshold_spec
  have hu := threshold_spec.routed_flow
  have hw (n : ℕ) (hn : n ∈ A) : w h n < W n := by
    have hnc := hc n hn
    have he : W n = incoming Kernel.E n := by
      simp only [W,capacity,if_neg hnc,f,Root.routed_incoming]
    rw [he]
    exact (w_anti (by norm_num) hh (ha.1 n hn)).trans_lt (Kernel.composite n (ha.1 n hn) hnc)
  have hb : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ A → ∑ n ∈ S, W n ≤ 1 := by
    intro S hS
    have hc' := hu.cut (primitive_subset ha hS) (R := fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
    simp only [one_mul] at hc'
    exact hc'.trans ((prime_finite_le hm.nonneg (fun _ hp => (Finset.mem_filter.mp hp).2)).trans_eq hm.eq)
  obtain ⟨hs,he⟩ := finite_to_infinite ha (fun n _ => Loss.cap_nonneg hu n) hb
  rcases A.eq_empty_or_nonempty with rfl|⟨n,hn⟩
  · simp [F]
  have hh' : 0 ≤ h := by linarith
  exact (((hm.sharp hh').1 A ha).tsum_lt_tsum (g := fun m : A => W m.val) (i := (⟨n,hn⟩ : A))
    (fun m : A => (hw m m.property).le) (hw n hn) hs).trans_le he

/-- Exact supremum, with nonattainment, after deleting any positive number
of starting layers. -/
theorem above_layers {h : ℝ} (hh : 0.78 ≤ h) (j : ℕ) (hj : 2 ≤ j) :
    (∀ A : Set ℕ, Primitive A → (∀ n ∈ A, j ≤ Ω n) → F h A < 1) ∧
      IsLUB {y : ℝ | ∃ A : Set ℕ, Primitive A ∧ (∀ n ∈ A, j ≤ Ω n) ∧ F h A = y} 1 := by
  have hu (A : Set ℕ) (ha : Primitive A) (hc : ∀ n ∈ A, j ≤ Ω n) : F h A < 1 := by
    refine composite_bound hh ha (fun n hn hp => ?_)
    have h := hc n hn
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at h
    omega
  refine ⟨hu, ⟨?_,?_⟩⟩
  · rintro _ ⟨A,ha,hc,rfl⟩
    exact (hu A ha hc).le
  intro c hc
  by_contra! he
  obtain ⟨k,hk,hgt⟩ := high_layer threshold_spec (by linarith : 0 ≤ h) he j
  exact hgt.not_ge (hc ⟨layer k,layer_primitive (by omega),fun _ hn => hk.le.trans_eq
    (show Ω _ = k from hn).symm,rfl⟩)

end Farhi
end
end PartFarhiConsequences
