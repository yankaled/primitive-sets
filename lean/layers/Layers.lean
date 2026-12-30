import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.Minimal
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

/-! ## TransportDet -/
section ModuleTransportDet
/-! Lemma 4, first part. Coefficients start at zero. Adding a variable x
is multiplication by the series 1/(1-xz), implemented by a recurrence.
The determinant is proved first for finite alphabets, then for limits. -/

open Filter Topology
namespace Whole.Transport

def geo (x : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j+1 => f (j+1) + x * geo x f j

def unitSeq (j : ℕ) : ℝ := if j = 0 then 1 else 0

def coeff : List ℝ → ℕ → ℝ
  | [] => unitSeq
  | x :: xs => geo x (coeff xs)

def shift (g : ℕ) (f : ℕ → ℝ) (j : ℕ) := if g ≤ j then f (j-g) else 0
def gap (g : ℕ) (f : ℕ → ℝ) (j : ℕ) := f j - shift g f j

def step (v : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | j+1 => f (j+1) - v * f j

lemma gap_add (g : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    gap g f (g+j) = f (g+j) - f j := by simp [gap, shift]

lemma shift_geo (g : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    shift g (geo x f) = geo x (shift g f) := by
  funext j
  induction j with
  | zero => cases g <;> simp [geo, shift]
  | succ j ih =>
    rw [geo, ← ih]
    rcases lt_trichotomy g (j+1) with h|h|h
    · have hj : g ≤ j := by omega
      simp only [shift, if_pos hj, if_pos h.le, Nat.succ_sub hj, geo]
    · subst g
      simp [shift, geo]
    · simp [shift, not_le.mpr h, show ¬g ≤ j by omega]

lemma gap_geo (g : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    gap g (geo x f) = geo x (gap g f) := by
  funext j
  induction j with
  | zero => simp [gap, shift_geo, geo]
  | succ j ih =>
    rw [geo, ← ih]
    simp only [gap, shift_geo, geo]
    ring

lemma step_geo (v x : ℝ) (f : ℕ → ℝ) :
    step v (geo x f) = geo x (step v f) := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [geo, ← ih]
    cases j <;> simp only [step, geo] <;> ring

/-- After a positive start, three further sign changes require this pattern. -/
def NoNPN (f : ℕ → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → f i < 0 → 0 < f j → f k < 0 → False

lemma geo_fall {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ)
    {i j : ℕ} (hi : i ≤ j) (ha : 0 ≤ geo x f i) (hb : geo x f j < 0) :
    ∃ n, i < n ∧ n ≤ j ∧ f n < 0 := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact absurd hb (not_lt.mpr ha)
  | succ j ih =>
    by_cases h : f (j+1) < 0
    · exact ⟨_, lt_of_le_of_ne hi (fun e => by rw [e] at ha; exact ha.not_gt hb), le_rfl, h⟩
    obtain ⟨n,h₁,h₂,h₃⟩ := ih (by
      by_contra! hh
      rw [show i = j+1 by omega] at ha
      exact ha.not_gt hb) (by
        by_contra! hh
        rw [geo] at hb
        exact (add_nonneg (le_of_not_gt h) (mul_nonneg hx hh)).not_gt hb)
    exact ⟨n,h₁,h₂.trans (Nat.le_succ _),h₃⟩

lemma geo_rise {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ)
    {i j : ℕ} (hi : i ≤ j) (ha : geo x f i ≤ 0) (hb : 0 < geo x f j) :
    ∃ n, i < n ∧ n ≤ j ∧ 0 < f n := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact absurd hb (not_lt.mpr ha)
  | succ j ih =>
    by_cases h : 0 < f (j+1)
    · exact ⟨_, lt_of_le_of_ne hi (fun e => by rw [e] at ha; exact ha.not_gt hb), le_rfl, h⟩
    obtain ⟨n,h₁,h₂,h₃⟩ := ih (by
      by_contra! hh
      rw [show i = j+1 by omega] at ha
      exact ha.not_gt hb) (by
        by_contra! hh
        rw [geo] at hb
        exact (add_nonpos (le_of_not_gt h) (mul_nonpos_of_nonneg_of_nonpos hx hh)).not_gt hb)
    exact ⟨n,h₁,h₂.trans (Nat.le_succ _),h₃⟩

lemma noNPN_geo {x : ℝ} (hx : 0 ≤ x) {f : ℕ → ℝ} (h0 : 0 ≤ f 0)
    (hf : NoNPN f) : NoNPN (geo x f) := by
  intro i j k hij hjk ha hb hc
  obtain ⟨a,_,ha₁,ha₂⟩ := geo_fall hx f (Nat.zero_le i) h0 ha
  obtain ⟨b,hb₀,hb₁,hb₂⟩ := geo_rise hx f hij.le ha.le hb
  obtain ⟨c,hc₀,_,hc₂⟩ := geo_fall hx f hjk.le hb.le hc
  exact hf a b c (ha₁.trans_lt hb₀) (hb₁.trans_lt hc₀) ha₂ hb₂ hc₂

@[simp] lemma coeff_zero (xs : List ℝ) : coeff xs 0 = 1 := by
  induction xs <;> simp_all [coeff, unitSeq, geo]

lemma noNPN_step_gap {g : ℕ} (hg : 0 < g) {v : ℝ} (hv : 0 < v)
    (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) : NoNPN (step v (gap g (coeff xs))) := by
  induction xs with
  | cons x xs ih =>
    rw [coeff, gap_geo, step_geo]
    apply noNPN_geo (hx x (by simp)) _ (ih (by grind))
    simp [step, gap, shift, hg.ne']
  | nil =>
    intro i j k hij hjk _ hj hk
    obtain _ | j := j
    · omega
    have hjg : j = g := by
      by_contra hh
      have h₁ : gap g (coeff []) (j+1) ≤ 0 := by
        simp [gap, shift, coeff, unitSeq]
        split_ifs <;> norm_num
      have h₂ : 0 ≤ gap g (coeff []) j := by
        simp [gap, shift, coeff, unitSeq]
        split_ifs <;> first | omega | norm_num
      rw [step] at hj
      exact (sub_nonpos.mpr (h₁.trans (mul_nonneg hv.le h₂))).not_gt hj
    obtain _ | k := k
    · omega
    have hk₁ : g < k := by omega
    have hk₂ : g < k+1 := by omega
    have h₁ : k - g ≠ 0 := by omega
    have h₂ : k+1 - g ≠ 0 := by omega
    simp [step, gap, shift, coeff, unitSeq, hk₁.le, hk₂.le, h₁, h₂,
      show k ≠ 0 by omega] at hk


def LC (f : ℕ → ℝ) := ∀ i j, i ≤ j → f i * f (j+1) ≤ f (i+1) * f j

lemma lc_of_adjacent {f : ℕ → ℝ} (hp : ∀ j, 0 < f j)
    (h : ∀ j, f j * f (j+2) ≤ f (j+1) * f (j+1)) : LC f := by
  have ha : Antitone (fun j => f (j+1) / f j) := by
    apply antitone_nat_of_succ_le
    intro j
    exact (div_le_div_iff₀ (hp _) (hp _)).mpr (by simpa [mul_comm] using h j)
  intro i j hij
  simpa [mul_comm] using (div_le_div_iff₀ (hp j) (hp i)).mp (ha hij)

lemma unitSeq_lc : LC unitSeq := by
  intro i j _
  simp [unitSeq]

lemma coeff_nonneg (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x) (j : ℕ) :
    0 ≤ coeff xs j := by
  induction xs generalizing j with
  | nil => simp [coeff, unitSeq]; split <;> norm_num
  | cons x xs ih =>
    induction j with
    | zero => simp
    | succ j hj =>
      rw [coeff, geo]
      exact add_nonneg (ih (by grind) _) (mul_nonneg (hx x (by simp)).le hj)

lemma coeff_pos {xs : List ℝ} (hn : xs ≠ []) (hx : ∀ x ∈ xs, 0 < x) (j : ℕ) :
    0 < coeff xs j := by
  obtain _ | ⟨x,xs⟩ := xs
  · exact (hn rfl).elim
  induction j with
  | zero => simp
  | succ j hj =>
    rw [coeff, geo]
    exact add_pos_of_nonneg_of_pos (coeff_nonneg xs (by grind) _) (mul_pos (hx x (by simp)) hj)

/-- The last summand of the expanded determinant is an explicit lower bound. -/
lemma geo_det {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} (hf : LC f) (j : ℕ) (i : ℕ)
    (hi : i+1 ≤ j) : x^(i+1) * f 0 * f j ≤
    geo x f (i+1) * f j - geo x f i * f (j+1) := by
  induction i with
  | zero =>
    simp only [geo, pow_succ, pow_zero, one_mul]
    linarith [hf 0 j (by omega)]
  | succ i ih =>
    have h := mul_le_mul_of_nonneg_left (ih (by omega)) hx.le
    rw [pow_succ]
    simp only [geo] at h ⊢
    linarith [hf (i+1) j (by omega)]

lemma geo_turan {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} (hf : LC f) (i : ℕ) :
    x^(i+1) * f 0 * f (i+1) ≤
    geo x f (i+1) * geo x f (i+1) - geo x f i * geo x f (i+2) := by
  refine (geo_det hx hf (i+1) i le_rfl).trans_eq ?_
  simp only [geo]
  ring

lemma coeff_lc (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x) : LC (coeff xs) := by
  induction xs with
  | nil => exact unitSeq_lc
  | cons x xs ih =>
    have hx' : ∀ y ∈ xs, 0 < y := by grind
    have hx0 := hx x (by simp)
    apply lc_of_adjacent (coeff_pos (by simp) hx)
    intro i
    rw [coeff]
    exact sub_nonneg.mp ((mul_nonneg
      (mul_nonneg (pow_nonneg hx0.le _) (coeff_nonneg xs hx' _))
      (coeff_nonneg xs hx' _)).trans (geo_turan hx0 (ih hx') i))

lemma coeff_summable (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x ∧ x < 1) :
    Summable (coeff xs) := by
  induction xs with
  | nil =>
    apply summable_of_ne_finset_zero (s := {0})
    simp [coeff, unitSeq]
  | cons x xs ih =>
    have h := ih (by grind)
    have he := hx x (by simp)
    have hp := coeff_nonneg (x :: xs) (by grind)
    apply summable_of_sum_range_le (c := (∑' i, coeff xs i) / (1-x)) hp
    intro n
    have h₁ := h.sum_le_tsum (Finset.range (n+1)) (fun i _ => coeff_nonneg xs (by grind) i)
    have h₂ : ∑ i ∈ Finset.range (n+1), coeff (x :: xs) i =
        ∑ i ∈ Finset.range (n+1), coeff xs i + x * ∑ i ∈ Finset.range n, coeff (x :: xs) i := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ' (coeff xs)]
      simp only [coeff, geo, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [Finset.sum_range_succ] at h₂
    apply (le_div_iff₀ (by linarith [he.2] : 0 < 1-x)).mpr
    linarith [hp n]

lemma gap_later_nonpos {g : ℕ} {f : ℕ → ℝ} (hp : ∀ j, 0 < f j) (hl : LC f)
    {i : ℕ} (hi : gap g f i ≤ 0) (j : ℕ) (hij : i ≤ j) : gap g f j ≤ 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ n _ ih =>
    have hn : g ≤ n := by
      by_contra hh
      simp [gap, shift, hh, (hp n).not_ge] at ih
    rw [gap, shift, if_pos hn] at ih
    rw [gap, shift, if_pos (by omega : g ≤ n+1), Nat.succ_sub hn]
    apply sub_nonpos.mpr
    apply le_of_mul_le_mul_left _ (hp (n-g))
    refine (hl (n-g) n (by omega)).trans ?_
    rw [mul_comm _ (f n)]
    exact mul_le_mul_of_nonneg_right (sub_nonpos.mp ih) (hp _).le

lemma gap_later_neg {g : ℕ} {f : ℕ → ℝ} (hp : ∀ j, 0 < f j) (hl : LC f)
    {i : ℕ} (hi : gap g f i < 0) (j : ℕ) (hij : i ≤ j) : gap g f j < 0 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ n _ ih =>
    have hn : g ≤ n := by
      by_contra hh
      simp [gap, shift, hh, (hp n).not_gt] at ih
    rw [gap, shift, if_pos hn] at ih
    rw [gap, shift, if_pos (by omega : g ≤ n+1), Nat.succ_sub hn]
    apply sub_neg.mpr
    apply lt_of_mul_lt_mul_left _ (hp (n-g)).le
    refine (hl (n-g) n (by omega)).trans_lt ?_
    rw [mul_comm _ (f n)]
    exact mul_lt_mul_of_pos_right (sub_neg.mp ih) (hp _)

lemma gap_eventual {g : ℕ} (hg : 0 < g) {f : ℕ → ℝ} (hp : ∀ j, 0 < f j)
    (hs : Summable f) (i : ℕ) : ∃ j, i < j ∧ gap g f j ≤ 0 := by
  by_contra! h
  have hl : ∀ n : ℕ, f i ≤ f (i+n*g) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_comm _ g]
      refine ih.trans (sub_pos.mp ?_).le
      rw [← gap_add]
      exact h _ (by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (hp i)))
  exact (hl N).not_gt (hN _ ((Nat.le_mul_of_pos_right N hg).trans (by omega)))


lemma turan_of_variation {f : ℕ → ℝ} (h0 : 0 < f 0)
    (hpos : ∀ i j, i ≤ j → f i ≤ 0 → f j ≤ 0)
    (hneg : ∀ i j, i ≤ j → f i < 0 → f j < 0)
    (htail : ∀ i, ∃ j, i < j ∧ f j ≤ 0)
    (hvar : ∀ v : ℝ, 0 < v → NoNPN (step v f)) (i : ℕ) :
    f i * f (i+2) ≤ f (i+1) * f (i+1) := by
  by_contra! h
  have hl := (mul_self_nonneg _).trans_lt h
  rcases (mul_pos_iff.mp hl) with ⟨ha,hc⟩ | ⟨ha,hc⟩
  · have hb : 0 < f (i+1) := lt_of_not_ge (fun hh => hc.not_ge (hpos _ _ (by omega) hh))
    have hv : f (i+1) / f i < f (i+2) / f (i+1) := by
      rw [div_lt_div_iff₀ ha hb, mul_comm (f (i+2))]
      exact h
    obtain ⟨v,hv₁,hv₂⟩ := exists_between hv
    have hv₀ := (div_pos hb ha).trans hv₁
    have he : step v f (i+1) < 0 := sub_neg.mpr ((div_lt_iff₀ ha).mp hv₁)
    have he' : 0 < step v f (i+2) := sub_pos.mpr ((lt_div_iff₀ hb).mp hv₂)
    have ht : ∀ n, i+2 ≤ n → 0 < f n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hc
      | succ n hn ih =>
        have hge : 0 ≤ step v f (n+1) :=
          le_of_not_gt (hvar v hv₀ _ _ _ (by omega) (by omega) he he')
        exact (mul_pos hv₀ ih).trans_le (sub_nonneg.mp hge)
    obtain ⟨n,hn,hn'⟩ := htail (i+2)
    exact hn'.not_gt (ht n hn.le)
  · have hb : f (i+1) < 0 := hneg _ _ (by omega) ha
    have hv : (-f (i+1)) / (-f i) < (-f (i+2)) / (-f (i+1)) := by
      rw [div_lt_div_iff₀ (neg_pos.mpr ha) (neg_pos.mpr hb)]
      linarith
    obtain ⟨v,hv₁,hv₂⟩ := exists_between hv
    have hv₀ := (div_pos (neg_pos.mpr hb) (neg_pos.mpr ha)).trans hv₁
    have he : 0 < step v f (i+1) := by
      rw [step]
      linarith [(div_lt_iff₀ (neg_pos.mpr ha)).mp hv₁]
    have he' : step v f (i+2) < 0 := by
      rw [step]
      linarith [(lt_div_iff₀ (neg_pos.mpr hb)).mp hv₂]
    have ht : ∀ n, n ≤ i → 0 < f n := by
      intro n
      induction n with
      | zero => exact fun _ => h0
      | succ n ih =>
        intro hn
        have hge : 0 ≤ step v f (n+1) :=
          le_of_not_gt (fun hlt => hvar v hv₀ _ _ _ (by omega) (by omega) hlt he he')
        exact (mul_pos hv₀ (ih (by omega))).trans_le (sub_nonneg.mp hge)
    exact ha.not_ge (ht i le_rfl).le

theorem gap_turan {g : ℕ} (hg : 0 < g) {xs : List ℝ} (hn : xs ≠ [])
    (hx : ∀ x ∈ xs, 0 < x ∧ x < 1) (i : ℕ) :
    gap g (coeff xs) i * gap g (coeff xs) (i+2) ≤
    gap g (coeff xs) (i+1) * gap g (coeff xs) (i+1) := by
  have hh : ∀ x ∈ xs, 0 < x := by grind
  have hp := coeff_pos hn hh
  have hl := coeff_lc xs hh
  apply turan_of_variation
  · simp [gap, shift, hg.ne']
  · exact fun _ _ hij hi => gap_later_nonpos hp hl hi _ hij
  · exact fun _ _ hij hi => gap_later_neg hp hl hi _ hij
  · exact gap_eventual hg hp (coeff_summable xs hx)
  · exact fun _ hv => noNPN_step_gap hg hv xs (by grind)


/-- The infinite alphabet enters only through its finite truncations. -/
def CoeffLimit (f : ℕ → ℝ) : Prop :=
  ∃ xs : ℕ → List ℝ, (∀ n, xs n ≠ []) ∧
    (∀ n x, x ∈ xs n → 0 < x ∧ x < 1) ∧
    ∀ i, Tendsto (fun n => coeff (xs n) i) atTop (𝓝 (f i))

lemma CoeffLimit.lc {f : ℕ → ℝ} (hf : CoeffLimit f) : LC f := by
  obtain ⟨xs,_,hx,hl⟩ := hf
  intro i j hij
  exact le_of_tendsto_of_tendsto' ((hl i).mul (hl (j+1))) ((hl (i+1)).mul (hl j))
    (fun n => coeff_lc (xs n) (fun x h => (hx _ x h).1) _ _ hij)

lemma CoeffLimit.geo {f : ℕ → ℝ} (hf : CoeffLimit f) {x : ℝ} (hx : 0 < x ∧ x < 1) :
    CoeffLimit (Whole.Transport.geo x f) := by
  obtain ⟨xs,_,hxs,hl⟩ := hf
  refine ⟨fun n => x :: xs n, by simp, ?_, ?_⟩
  · simp only [List.mem_cons]
    rintro n y (rfl|h)
    · exact hx
    · exact hxs n y h
  · intro i
    simp only [coeff]
    induction i with
    | zero => exact hl _
    | succ i ih =>
      simp only [Whole.Transport.geo]
      exact (hl _).add (ih.const_mul x)

theorem CoeffLimit.gap_turan {f : ℕ → ℝ} (hf : CoeffLimit f) {g : ℕ} (hg : 0 < g)
    (i : ℕ) : gap g f i * gap g f (i+2) ≤ gap g f (i+1) * gap g f (i+1) := by
  obtain ⟨xs,hn,hx,hl⟩ := hf
  have h : ∀ j, Tendsto (fun n => gap g (coeff (xs n)) j) atTop (𝓝 (gap g f j)) := by
    intro j
    by_cases hj : g ≤ j
    · simpa only [gap, shift, if_pos hj] using (hl j).sub (hl (j-g))
    · simpa only [gap, shift, if_neg hj, sub_zero] using hl j
  exact le_of_tendsto_of_tendsto' ((h i).mul (h (i+2))) ((h (i+1)).mul (h (i+1)))
    (fun n => Whole.Transport.gap_turan hg (hn n) (hx n) i)

end Whole.Transport
end ModuleTransportDet

/-! ## Basic -/
section ModuleBasic
namespace Whole

def wt (s h : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-s) / (h + Real.log n)
def rank (n : ℕ) := n.primeFactorsList.length
def layer (j : ℕ) : Set ℕ := {n | n ≠ 0 ∧ rank n = j}
def rough (m j : ℕ) : Set ℕ :=
  {n | n ∈ layer j ∧ ∀ p : ℕ, p.Prime → p ∣ n → m ≤ p}
def mass (w : ℕ → ℝ) (S : Set ℕ) : ℝ := ∑' n, S.indicator w n
def U (m j : ℕ) (s h : ℝ) : ℝ := mass (wt s h) (rough m j)
def Down (I : Set ℕ) : Prop := ∀ ⦃n d : ℕ⦄, n ∈ I → d ∣ n → d ∈ I
def Shift (I : Set ℕ) : Prop :=
  ∀ ⦃p q u : ℕ⦄, p.Prime → q.Prime → p < q → p*u ∈ I → q*u ∈ I
def parents (I : Set ℕ) : Set ℕ :=
  {n | n ≠ 0 ∧ ∀ (p d : ℕ), p.Prime → n = p*d → d ∈ I}
def boundary (I : Set ℕ) := parents I \ I
def value (w : ℕ → ℝ) (I : Set ℕ) := mass w (parents I) - mass w I
def IdealOK (I : Set ℕ) := 0 ∉ I ∧ 1 ∈ I ∧ Down I
def Optimal (w : ℕ → ℝ) (I : Set ℕ) :=
  ∀ J : Set ℕ, IdealOK J → value w J ≤ value w I
def Primitive (A : Set ℕ) : Prop :=
  (∀ n ∈ A, 2 ≤ n) ∧ (∀ m ∈ A, ∀ n ∈ A, m ∣ n → m = n)
def Wins (w : ℕ → ℝ) (A : Set ℕ) : Prop :=
  Primitive A ∧ ∀ B, Primitive B → mass w B ≤ mass w A
end Whole
end ModuleBasic

/-! ## SlicesCore -/
section ModuleSlicesCore
/-!
The final prime at which the slices change. We use Dickson's lemma on prime
tuples, keeping all permutations. The variable prime can then occupy the
first coordinate throughout.
-/
namespace Whole.Last

variable {I : Set ℕ} {d m n p q u x j : ℕ}

lemma rank_mul (hd : d ≠ 0) (hx : x ≠ 0) :
    rank (d*x) = rank d + rank x := by
  simpa [rank] using (Nat.perm_primeFactorsList_mul hd hx).length_eq

lemma rank_prime (hp : p.Prime) (hx : x ≠ 0) :
    rank (p*x) = rank x + 1 := by
  rw [rank_mul hp.ne_zero hx]
  simp [rank, Nat.primeFactorsList_prime hp, Nat.add_comm]

lemma rank_pow (hp : p.Prime) (a : ℕ) : rank (p^a) = a := by
  simp [rank, hp.primeFactorsList_pow]

lemma one_of_rank (hx : x ∈ layer 0) : x = 1 := by
  have h : x.primeFactorsList = [] := List.length_eq_zero_iff.mp hx.2
  exact ((Nat.primeFactorsList_eq_nil x).mp h).resolve_left hx.1

lemma split_rank (hx : x ∈ layer (j+1)) :
    ∃ p a : ℕ, p.Prime ∧ x = p*a ∧ a ∈ layer j := by
  have h : x ≠ 1 := by
    intro e
    have h' := hx.2
    simp [e,rank] at h'
  obtain ⟨p,hp,a,ha⟩ := Nat.exists_prime_and_dvd h
  subst x
  have han : a ≠ 0 := right_ne_zero_of_mul hx.1
  have hr := hx.2
  rw [rank_prime hp han] at hr
  exact ⟨p,a,hp,rfl,han,by omega⟩

lemma rough_mul (hp : p.Prime) (hle : m ≤ p) (hx : x ∈ rough m j) :
    p*x ∈ rough m (j+1) := by
  refine ⟨⟨mul_ne_zero hp.ne_zero hx.1.1, by rw [rank_prime hp hx.1.1, hx.1.2]⟩, ?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with e|e
  · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp e]
  exact hx.2 q hq e

lemma rough_split (hx : x ∈ rough m (j+1)) :
    ∃ p a : ℕ, p.Prime ∧ m ≤ p ∧ x = p*a ∧ a ∈ rough m j := by
  obtain ⟨p,a,hp,e,ha⟩ := split_rank hx.1
  subst x
  exact ⟨p,a,hp,hx.2 p hp (Nat.dvd_mul_right p a),rfl,ha,fun q hq hd =>
    hx.2 q hq (dvd_trans hd (Nat.dvd_mul_left a p))⟩

lemma rough_pow (hp : p.Prime) (a : ℕ) : p^a ∈ rough p a := by
  refine ⟨⟨pow_ne_zero _ hp.ne_zero, rank_pow hp _⟩, ?_⟩
  intro q hq hd
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)).symm.le

/-- Replace all prime factors of x by those of y, keeping the common factor d. -/
lemma replace_all {y : ℕ} (hx : x ∈ layer j) (hy : y ∈ layer j)
    (swap : ∀ p q u : ℕ, p.Prime → q.Prime → p ∣ x → q ∣ y →
      p*u ∈ I → q*u ∈ I) (h : d*x ∈ I) : d*y ∈ I := by
  induction j generalizing d x y with
  | zero => rwa [one_of_rank hy, ← one_of_rank hx]
  | succ j ih =>
    obtain ⟨p,a,hp,ex,ha⟩ := split_rank hx
    obtain ⟨q,b,hq,ey,hb⟩ := split_rank hy
    subst x y
    rw [mul_left_comm] at h
    have h' := swap p q (d*a) hp hq (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..) h
    rw [← mul_assoc] at h'
    rw [mul_left_comm, ← mul_assoc]
    apply ih ha hb _ h'
    exact fun l r v hl hr hla hrb => swap l r v hl hr
      (dvd_trans hla (Nat.dvd_mul_left ..)) (dvd_trans hrb (Nat.dvd_mul_left ..))

private lemma uniform_bound (P : ℕ → ℕ → Prop) (h : ∀ i, ∃ k, P i k) (b : ℕ) :
    ∃ K, ∀ i ≤ b, ∃ k ≤ K, P i k := by
  induction b with
  | zero =>
    obtain ⟨k,hk⟩ := h 0
    exact ⟨k, fun i hi => by obtain rfl : i = 0 := (by omega); exact ⟨k,le_rfl,hk⟩⟩
  | succ b ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨k,hk⟩ := h (b+1)
    refine ⟨max K k, fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl|hlt
    · exact ⟨k, le_max_right .., hk⟩
    obtain ⟨l,hl,hl'⟩ := hK i (by omega)
    exact ⟨l,le_trans hl (le_max_left ..),hl'⟩

def StableAt (I : Set ℕ) (j M : ℕ) : Prop :=
  ∀ (p q u : ℕ), p.Prime → q.Prime → M < p → M < q → u ∈ layer j →
    p*u ∈ I → q*u ∈ I

private lemma tuple_shift (sh : Shift I) {f g : Fin j → ℕ}
    (hf : ∀ i, (f i).Prime) (hg : ∀ i, (g i).Prime) (hle : f ≤ g)
    (h : d * (∏ i, f i) ∈ I) : d * (∏ i, g i) ∈ I := by
  induction j generalizing d with
  | zero => simpa using h
  | succ j ih =>
    rw [Fin.prod_univ_succ,mul_left_comm] at h ⊢
    have h' : g 0 * (d * ∏ i : Fin j, f i.succ) ∈ I := by
      rcases (hle 0).eq_or_lt with e|e
      · rwa [← e]
      exact sh (hf 0) (hg 0) e h
    rw [← mul_assoc] at h' ⊢
    exact ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => hf _)
      (fun i => hg _) (fun i => hle i.succ) h'

private lemma tuple_of_rank (hu : u ∈ layer j) :
    ∃ f : Fin j → ℕ, (∀ i, (f i).Prime) ∧ (∏ i, f i) = u := by
  rw [← hu.2]
  refine ⟨fun i => u.primeFactorsList[i.val], fun i => ?_, ?_⟩
  · exact Nat.prime_of_mem_primeFactorsList (List.getElem_mem _)
  exact (Fin.prod_univ_getElem _).trans (Nat.prod_primeFactorsList hu.1)

/-- Dickson's lemma makes the set of minimal prime tuples finite. Once
both first coordinates exceed its bound, dominance is unchanged. -/
lemma stable_rank (sh : Shift I) (j : ℕ) : ∃ M, StableAt I j M := by
  let P (f : Fin (j+1) → ℕ) := (∀ i, (f i).Prime) ∧ (∏ i, f i) ∈ I
  have hf : {f | Minimal P f}.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    exact fun _ ha _ hb ne le => ne (le_antisymm le (hb.2 ha.1 le))
  obtain ⟨M,hM⟩ := (hf.image (fun f => f 0)).bddAbove
  refine ⟨M,fun p q u hp hq _ hMq hu hpu => ?_⟩
  obtain ⟨f,hf',e⟩ := tuple_of_rank hu
  let F (a : ℕ) : Fin (j+1) → ℕ := Fin.cons a f
  have primeF (a : ℕ) (ha : a.Prime) : ∀ i, (F a i).Prime := by
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · simpa [F] using ha
    simpa [F] using hf' t
  have prodF (a : ℕ) : (∏ i, F a i) = a*u := by
    simp only [F, Fin.prod_cons, e]
  have hv : P (F p) := ⟨primeF p hp, by rwa [prodF]⟩
  obtain ⟨g,hg,hmin⟩ := exists_minimal_le_of_wellFoundedLT P _ hv
  have hle : g ≤ F q := by
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · have hb : g 0 ≤ M := hM ⟨g,hmin,rfl⟩
      simpa [F] using hb.trans hMq.le
    simpa [F] using hg t.succ
  have h := tuple_shift (d := 1) sh hmin.1.1 (primeF q hq) hle (by simpa using hmin.1.2)
  rwa [one_mul,prodF] at h

def Flat (I : Set ℕ) (r : ℕ) : Prop :=
  ∀ (p q u : ℕ), p.Prime → q.Prime → r < p → r < q → p*u ∈ I → q*u ∈ I

lemma flat_eventually (sh : Shift I) (hz : 0 ∉ I) (hb : ∃ N, ∀ n ∈ I, rank n < N) :
    ∃ r, Flat I r := by
  obtain ⟨N,hN⟩ := hb
  obtain ⟨K,hK⟩ := uniform_bound (StableAt I) (stable_rank sh) N
  refine ⟨K, fun p q u hp hq hKp hKq hpu => ?_⟩
  have hu : u ≠ 0 := by rintro rfl; simp [hz] at hpu
  have hr := hN _ hpu
  rw [rank_prime hp hu] at hr
  obtain ⟨k,hk,hk'⟩ := hK (rank u) (by omega)
  exact hk' p q u hp hq (by omega) (by omega) ⟨hu,rfl⟩ hpu

end Whole.Last
end ModuleSlicesCore

/-! ## Mass -/
section ModuleMass
open Set
namespace Whole
variable {S T I J : Set ℕ} {w : ℕ → ℝ} {s h : ℝ} {d : ℕ}

theorem mass_mono (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (h : S ⊆ T) :
    mass w S ≤ mass w T := by
  apply (hw.indicator S).tsum_le_tsum _ (hw.indicator T)
  intro n
  by_cases e : n ∈ S
  · simp [e,h e]
  · rw [Set.indicator_of_notMem e]
    exact Set.indicator_nonneg (fun i _ => hn i) _

theorem mass_union (hw : Summable w) (h : Disjoint S T) :
    mass w (S ∪ T) = mass w S + mass w T := by
  unfold mass
  rw [Set.indicator_union_of_disjoint h, (hw.indicator S).tsum_add (hw.indicator T)]

theorem mass_sdiff (hw : Summable w) (h : T ⊆ S) : mass w (S \ T) = mass w S - mass w T := by
  have hd : Disjoint (S \ T) T := disjoint_left.mpr fun _ a b => a.2 b
  have he : (S \ T) ∪ T = S := by
    ext x
    exact ⟨fun hx => hx.elim And.left (fun t => h t), fun hx => by
      by_cases ht : x ∈ T
      · exact .inr ht
      · exact .inl ⟨hx, ht⟩⟩
  exact eq_sub_of_add_eq ((mass_union hw hd).symm.trans (congrArg (mass w) he))

theorem value_boundary (hw : Summable w) (hi : IdealOK I) :
    value w I = mass w (boundary I) := by
  symm
  apply mass_sdiff hw
  intro n hn
  exact ⟨fun z => hi.1 (z ▸ hn), fun p d _ eq => hi.2.2 hn (by rw [eq]; exact Nat.dvd_mul_left d p)⟩

theorem mass_swap (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (hi : IdealOK I) (ho : Optimal w I)
    (hj : IdealOK J) (hnew : S ⊆ boundary J \ boundary I)
    (hold : boundary I \ boundary J ⊆ T) : mass w S ≤ mass w T := by
  have le := ho J hj
  rw [value_boundary hw hi, value_boundary hw hj] at le
  refine (mass_mono hw hn hnew).trans (le_trans ?_ (mass_mono hw hn hold))
  have aux (A B : Set ℕ) : mass w (A \ B) = mass w A - mass w (A ∩ B) := by
    rw [← mass_sdiff hw inter_subset_left]
    congr 1
    ext
    simp
  rw [aux, aux (boundary I), inter_comm (boundary I)]
  gcongr

theorem mass_image {f : ℕ → ℕ} (hf : Function.Injective f) (S : Set ℕ) (w : ℕ → ℝ) :
    mass w (f '' S) = mass (w ∘ f) S := by
  unfold mass
  rw [← hf.tsum_eq (f := (f '' S).indicator w)]
  · exact tsum_congr (fun _ => Set.indicator_image hf)
  · intro x hx
    by_contra e
    exact hx (Set.indicator_of_notMem (fun h => e (Set.image_subset_range _ _ h)) _)

theorem mass_rough (_hs : 1 < s) (_hh : 0 ≤ h) (hd : d ≠ 0) (m j : ℕ) :
    mass (wt s h) ((fun x => d*x) '' rough m j) = (d : ℝ)^(-s) * U m j s (h+Real.log d) := by
  have inj : Function.Injective (fun x => d*x) := fun _ _ he => Nat.mul_left_cancel (Nat.pos_of_ne_zero hd) he
  rw [mass_image inj]
  unfold U mass
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases a : n ∈ rough m j
  · rw [indicator_of_mem a, indicator_of_mem a]
    have hn := a.1.1
    simp only [Function.comp_apply, wt, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg n),
      Real.log_mul (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hn), add_assoc, mul_div_assoc]
  · simp [a]
end Whole
end ModuleMass

/-! ## Pure -/
section ModulePure
namespace Whole

/-- Pure-power mass of rough numbers with j prime factors. -/
def P (m : ℕ) (t : ℝ) (j : ℕ) :=
  mass (fun n : ℕ => (n:ℝ)^(-t)) (rough m j)

end Whole
end ModulePure

/-! ## PureDeriv -/
section ModulePureDeriv
open Set
namespace Whole
variable {m j n : ℕ} {t : ℝ}

def raw (m j : ℕ) (n : ℕ) (t : ℝ) :=
  (rough m j).indicator (fun k : ℕ => (k:ℝ)^(-t)) n

lemma raw_nn (m j n : ℕ) (t : ℝ) : 0 ≤ raw m j n t :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _

lemma raw_sum (m j : ℕ) (ht : 1 < t) : HasSum (fun n => raw m j n t) (P m t j) :=
  ((Real.summable_nat_rpow.mpr (show -t < -1 by linarith)).indicator (rough m j)).hasSum

lemma raw_der (m j n : ℕ) (t : ℝ) :
    HasDerivAt (raw m j n) (-(Real.log n * raw m j n t)) t := by
  by_cases hn : n ∈ rough m j
  · have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn.1.1)
    have he : raw m j n = fun t => Real.exp (Real.log n * -t) := by
      ext x
      simp only [raw, indicator_of_mem hn, Real.rpow_def_of_pos h]
    rw [he]
    convert (((hasDerivAt_id' t).neg.const_mul (Real.log n)).exp) using 1
    simp only [Pi.neg_apply]
    ring
  have he : raw m j n = fun _ => 0 := by ext x; simp [raw,hn]
  simp only [he,mul_zero,neg_zero]
  exact hasDerivAt_const t 0

lemma log_weight_bound {a e : ℝ} (he : 0 < e) (ht : a < t) (m j n : ℕ) :
    ‖-(Real.log n * raw m j n t)‖ ≤ (n:ℝ)^(-(a-e)) * e⁻¹ := by
  rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (raw_nn ..))]
  by_cases hn : n ∈ rough m j
  · have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn.1.1)
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn.1.1
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h e)
    rw [Real.log_rpow h] at hl
    rw [raw,indicator_of_mem hn,← div_eq_mul_inv, le_div_iff₀ he]
    calc
      _ = e * Real.log n * (n:ℝ)^(-t) := by ring
      _ ≤ (n:ℝ)^e * (n:ℝ)^(-t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by rw [← Real.rpow_add h]; exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  rw [raw,indicator_of_notMem hn, mul_zero]
  positivity

theorem P_deriv (m j : ℕ) (ht : 1 < t) :
    ∃ d, HasDerivAt (fun u => P m u j) (-d) t ∧
    HasSum (fun n : ℕ => Real.log n * raw m j n t) d := by
  let e := (t-1)/3
  let a := t-e
  have he : 0 < e := by unfold e; linarith
  have hy : t ∈ Ioi a := by show a < t; unfold a; linarith
  have hu := (Real.summable_nat_rpow.mpr (show -(a-e) < -1 by unfold a e; linarith)).mul_right e⁻¹
  have hbound := fun n u (h : u ∈ Ioi a) => log_weight_bound he h m j n
  have hs : Summable (fun n : ℕ => Real.log n * raw m j n t) := by
    apply Summable.of_norm_bounded hu
    intro n
    simpa only [norm_neg] using hbound n t hy
  refine ⟨_,?_,hs.hasSum⟩
  have hd := hasDerivAt_tsum_of_isPreconnected (g := raw m j)
    (g' := fun n u => -(Real.log n * raw m j n u)) hu isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => raw_der m j n y) hbound hy (raw_sum m j ht).summable hy
  rw [tsum_neg] at hd
  exact hd
end Whole
end ModulePureDeriv

/-! ## Tails -/
section ModuleTails
open Set
namespace Whole

private theorem cap_summable {f R : ℕ → ℝ} (hf : Summable f) (fnn : ∀ n, 0 ≤ f n)
    (rn : ∀ n, 0 ≤ R n) (rm : Monotone R) (k : ℕ → ℕ) (N : ℕ) :
    Summable (fun i => R (min N (k i)) * f i) := by
  exact (hf.mul_left (R N)).of_nonneg_of_le (fun i => mul_nonneg (rn _) (fnn i))
    (fun i => mul_le_mul_of_nonneg_right (rm (min_le_left _ _)) (fnn i))

private theorem cap_step {f R : ℕ → ℝ} (hf : Summable f) (fnn : ∀ n, 0 ≤ f n)
    (rn : ∀ n, 0 ≤ R n) (rm : Monotone R) (k : ℕ → ℕ) (N : ℕ) :
    (∑' i, R (min (N+1) (k i)) * f i) = (∑' i, R (min N (k i)) * f i) +
      (R (N+1) - R N) * mass f {i | N+1 ≤ k i} := by
  unfold mass
  rw [← tsum_mul_left, ← (cap_summable hf fnn rn rm k N).tsum_add
      ((hf.indicator _).mul_left _)]
  apply tsum_congr
  intro i
  by_cases e : N+1 ≤ k i
  · rw [indicator_of_mem (show i ∈ {i | N+1 ≤ k i} from e), min_eq_left e,
        min_eq_left (show N ≤ k i by omega)]
    ring
  · rw [indicator_of_notMem (show i ∉ {i | N+1 ≤ k i} from e), min_eq_right (show k i ≤ N+1 by omega),
        min_eq_right (show k i ≤ N by omega)]
    simp

/-- Upper-tail comparisons imply comparison after an increasing weight change.
The maps u and v specify the locations of the atoms. -/
theorem transport_tails {f g R : ℕ → ℝ} {u v : ℕ → ℕ}
    (hf : Summable f) (hg : Summable g) (fnn : ∀ n, 0 ≤ f n) (gnn : ∀ n, 0 ≤ g n)
    (rn : ∀ n, 0 ≤ R n) (rm : Monotone R)
    (h : ∀ x : ℕ, mass f {i | x ≤ u i} ≤ mass g {i | x ≤ v i})
    (hf' : Summable (fun i => R (u i)*f i)) (hg' : Summable (fun i => R (v i)*g i)) :
    (∑' i, R (u i)*f i) ≤ ∑' i, R (v i)*g i := by
  have step (N : ℕ) : (∑' i, R (min N (u i))*f i) ≤ ∑' i, R (min N (v i))*g i := by
    induction N with
    | zero =>
      have h0 := h 0
      simp [mass] at h0
      simp only [Nat.zero_min, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left h0 (rn 0)
    | succ n ih =>
      rw [cap_step hf fnn rn rm, cap_step hg gnn rn rm]
      exact add_le_add ih (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (rm (Nat.le_succ _))))
  apply hf'.tsum_le_of_sum_le
  intro F
  let N := F.sup u
  have he : ∑ i ∈ F, R (u i) * f i = ∑ i ∈ F, R (min N (u i)) * f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [min_eq_right (show u i ≤ N from Finset.le_sup hi)]
  rw [he]
  exact le_trans ((cap_summable hf fnn rn rm u N).sum_le_tsum F
    (fun i _ => mul_nonneg (rn _) (fnn i))) ((step N).trans
      ((cap_summable hg gnn rn rm v N).tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_right (rm (min_le_right _ _)) (gnn i)) hg'))
end Whole
end ModuleTails

/-! ## Weights -/
section ModuleWeights
open Set
namespace Whole
variable {s h : ℝ} {p q u : ℕ}

theorem wt_nonneg (s : ℝ) (hh : 0 ≤ h) (n : ℕ) : 0 ≤ wt s h n :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (add_nonneg hh (Real.log_natCast_nonneg _))

theorem wt_pos (s : ℝ) (hh : 0 ≤ h) {n : ℕ} (hn : 2 ≤ n) : 0 < wt s h n := by
  have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (add_pos_of_nonneg_of_pos hh (Real.log_pos h1))

theorem wt_summable (hs : 1 < s) (hh : 0 ≤ h) : Summable (wt s h) := by
  have hsum := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  let a := (Real.log 2)⁻¹
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded_eventually (hsum.mul_right a) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h3 := Real.log_le_log (by norm_num : (0:ℝ) < 2) h2
  rw [Real.norm_of_nonneg (wt_nonneg s hh n)]
  simp only [wt, a]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using one_div_le_one_div_of_le ha (show Real.log 2 ≤ h + Real.log n by linarith))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

def ratio (s h : ℝ) (p q u : ℕ) :=
  ((q:ℝ)^(-s) / (p:ℝ)^(-s)) *
    ((h + Real.log p + Real.log u) / (h + Real.log q + Real.log u))

theorem ratio_nonneg (s : ℝ) (hh : 0 ≤ h) (p q u : ℕ) : 0 ≤ ratio s h p q u := by
  have hp := Real.log_natCast_nonneg p
  have hq := Real.log_natCast_nonneg q
  have hu := Real.log_natCast_nonneg u
  unfold ratio
  positivity

theorem ratio_eq (s : ℝ) (hh : 0 ≤ h) (hp : p.Prime) (hq : q.Prime) (hu : u ≠ 0) :
    ratio s h p q u * wt s h (p*u) = wt s h (q*u) := by
  have hl : 0 < h + Real.log p + Real.log u :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hh (Real.log_pos (by exact_mod_cast hp.one_lt)))
      (Real.log_natCast_nonneg _)
  have pl : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ql : (0:ℝ) < q := by exact_mod_cast hq.pos
  have ul : (0:ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hu
  have hpp := Real.rpow_pos_of_pos pl (-s)
  unfold ratio wt
  rw [Nat.cast_mul, Nat.cast_mul, Real.mul_rpow pl.le ul.le, Real.mul_rpow ql.le ul.le,
      Real.log_mul pl.ne' ul.ne', Real.log_mul ql.ne' ul.ne', ← add_assoc, ← add_assoc]
  have hq' : 0 < h + Real.log q + Real.log u :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hh (Real.log_pos (by exact_mod_cast hq.one_lt)))
      (Real.log_natCast_nonneg _)
  field_simp

theorem ratio_step (s : ℝ) (hh : 0 ≤ h) (hp : p.Prime) (pq : p < q)
    {u v : ℕ} (hl : Real.log u < Real.log v) :
    ratio s h p q u < ratio s h p q v := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 : (p:ℝ) < q := by exact_mod_cast pq
  have pl := Real.log_pos h1
  have ql := Real.log_lt_log (by linarith) h2
  have hu := Real.log_natCast_nonneg u
  unfold ratio
  apply mul_lt_mul_of_pos_left _ (div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr ql)]

theorem ratio_mono (s : ℝ) (hh : 0 ≤ h) (hp : p.Prime) (pq : p < q) :
    Monotone (ratio s h p q) := by
  intro u v huv
  have l : Real.log u ≤ Real.log v := by
    by_cases hu : u = 0
    · simpa [hu] using Real.log_natCast_nonneg v
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hu) (by exact_mod_cast huv)
  rcases l.eq_or_lt with e|e
  · unfold ratio; rw [e]
  exact (ratio_step s hh hp pq e).le
theorem ratio_bound (s : ℝ) (hh : 0 ≤ h) (hp : p.Prime) (pq : p < q) (u : ℕ) :
    ratio s h p q u ≤ (q:ℝ)^(-s) / (p:ℝ)^(-s) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 : (p:ℝ) < q := by exact_mod_cast pq
  have pl := Real.log_pos h1
  have ql := Real.log_lt_log (by linarith) h2
  have hu := Real.log_natCast_nonneg u
  unfold ratio
  apply mul_le_of_le_one_right (by positivity)
  exact (div_le_one (by linarith)).mpr (by linarith)
end Whole
end ModuleWeights

/-! ## Exchange -/
section ModuleExchange
open Set
namespace Whole
variable {s h : ℝ} {p q : ℕ} {I : Set ℕ}

def alt (I : Set ℕ) (p q : ℕ) : Set ℕ := {u | p*u ∈ I ∧ q*u ∉ I}
def cost (I : Set ℕ) (p q x : ℕ) : Set ℕ := (p * ·) '' {u | u ∈ alt I p q ∧ x ≤ 2*u}
def lost (I : Set ℕ) (p q : ℕ) : Set ℕ :=
  {v | p*v ∈ parents I ∧ ∃ (l u : ℕ), l.Prime ∧ v = l*u ∧ u ∈ alt I p q}

theorem del_ok (hi : IdealOK I) (hp : p.Prime) (q x : ℕ) :
    IdealOK (I \ cost I p q x) := by
  refine ⟨fun e => hi.1 e.1, ⟨hi.2.1,?_⟩, ?_⟩
  · rintro ⟨u,_,e⟩
    exact hp.ne_one (Nat.dvd_one.mp ⟨u,e.symm⟩)
  · intro n d hn hd
    refine ⟨hi.2.2 hn.1 hd,?_⟩
    rintro ⟨u,⟨hu,ge⟩,rfl⟩
    obtain ⟨k, e⟩ := hd
    have kn : k ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at e
      exact hi.1 (e ▸ hn.1)
    apply hn.2
    rw [mul_assoc] at e
    refine ⟨u*k, ⟨⟨e ▸ hn.1,?_⟩,?_⟩, e.symm⟩
    · intro h
      apply hu.2
      apply hi.2.2 h
      rw [← mul_assoc]
      exact dvd_mul_right _ _
    · exact ge.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero kn)))

theorem add_ok (hi : IdealOK I) (hq : q.Prime) (p : ℕ) :
    IdealOK (I ∪ (q * ·) '' alt I p q) := by
  refine ⟨?_, Or.inl hi.2.1, ?_⟩
  · rintro (e|⟨u, hu,e⟩)
    · exact hi.1 e
    have := (mul_eq_zero.mp e).resolve_left hq.ne_zero
    exact hi.1 (by simpa [this] using hu.1)
  · intro n d hn hd
    rcases hn with hn|⟨u,hu,rfl⟩
    · exact .inl (hi.2.2 hn hd)
    rcases Nat.dvd_mul.mp hd with ⟨x,y,hx,hy,rfl⟩
    rcases (Nat.dvd_prime hq).mp hx with h1|h1
    · rw [h1,one_mul]
      exact .inl (hi.2.2 hu.1 (dvd_trans hy (Nat.dvd_mul_left u p)))
    rw [h1]
    by_cases e : q*y ∈ I
    · exact .inl e
    exact .inr ⟨y,⟨hi.2.2 hu.1 (Nat.mul_dvd_mul_left p hy),e⟩,rfl⟩

theorem del_lost (p q x : ℕ) (I : Set ℕ) :
    parents I \ parents (I \ cost I p q x) ⊆ (p * ·) '' {v | v ∈ lost I p q ∧ x ≤ v} := by
  rintro n ⟨hn,e⟩
  by_contra contra
  apply e
  refine ⟨hn.1, ?_⟩
  intro l d hl he
  refine ⟨hn.2 l d hl he,?_⟩
  rintro ⟨u,⟨hu,hx⟩,rfl⟩
  apply contra
  have eq : p * (l * u) = n := by rw [he]; ring
  exact ⟨l*u,⟨⟨eq.symm ▸ hn,l,u,hl,rfl,hu⟩,hx.trans (Nat.mul_le_mul_right _ hl.two_le)⟩,eq⟩

theorem add_gain (_hi : IdealOK I) (hp : p.Prime) (hq : q.Prime) :
    (q * ·) '' lost I p q ⊆ parents (I ∪ (q * ·) '' alt I p q) \ parents I := by
  rintro n ⟨v, ⟨hv, l, u, hl, ev, hu⟩, rfl⟩
  have vn : v ≠ 0 := fun e => hv.1 (by simp [e])
  refine ⟨⟨mul_ne_zero hq.ne_zero vn, ?_⟩, fun h0 =>
    hu.2 (h0.2 l (q*u) hl (by rw [ev]; ring))⟩
  intro a d ha e
  rcases ha.dvd_mul.mp (show a ∣ q*v from ⟨d,e⟩) with h|h
  · have aq : a = q := ((Nat.dvd_prime hq).mp h).resolve_left ha.ne_one
    subst a
    have : v = d := Nat.mul_left_cancel hq.pos e
    exact .inl (this ▸ hv.2 p v hp rfl)
  · obtain ⟨b,hb⟩ := h
    have db : d = q*b := Nat.mul_left_cancel ha.pos (by rw [← e,hb]; ring)
    rw [db]
    by_cases i : q*b ∈ I
    · exact .inl i
    exact .inr ⟨b,⟨hv.2 a (p*b) ha (by rw [hb]; ring),i⟩,rfl⟩
end Whole
end ModuleExchange

/-! ## Changes -/
section ModuleChanges
open Set
namespace Whole
variable {w : ℕ → ℝ} {I D E : Set ℕ} {p q : ℕ}

theorem opt_remove (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (ho : Optimal w I)
    (hd : D ⊆ I) (hok : IdealOK (I \ D)) (he : parents I \ parents (I \ D) ⊆ E) :
    mass w D ≤ mass w E := by
  have sub : parents (I \ D) ⊆ parents I := by
    intro n h
    exact ⟨h.1, fun p d hp e => (h.2 p d hp e).1⟩
  have h := ho _ hok
  have l := mass_mono hw hn he
  rw [mass_sdiff hw sub] at l
  unfold value at h
  rw [mass_sdiff hw hd] at h
  linarith

theorem opt_add (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (ho : Optimal w I)
    (hd : Disjoint I D) (hok : IdealOK (I ∪ D)) (he : E ⊆ parents (I ∪ D) \ parents I) :
    mass w E ≤ mass w D := by
  have sub : parents I ⊆ parents (I ∪ D) := by
    intro n h
    exact ⟨h.1, fun p d hp e => Or.inl (h.2 p d hp e)⟩
  have h := ho _ hok
  have l := mass_mono hw hn he
  rw [mass_sdiff hw sub] at l
  unfold value at h
  rw [mass_union hw hd] at h
  linarith

theorem mul_inj {p : ℕ} (hp : 0 < p) : Function.Injective (p * ·) :=
  fun _ _ => Nat.mul_left_cancel hp

theorem exchange_tail (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (hi : IdealOK I)
    (ho : Optimal w I) (hp : p.Prime) (q x : ℕ) :
    mass ((alt I p q).indicator (w ∘ (p * ·))) {i | x ≤ 2*i} ≤
      mass ((lost I p q).indicator (w ∘ (p * ·))) {i | x ≤ i} := by
  have hd : cost I p q x ⊆ I := by
    rintro _ ⟨u,hu,rfl⟩
    exact hu.1.1
  have h := opt_remove hw hn ho hd (del_ok hi hp q x) (del_lost p q x I)
  unfold cost at h
  rw [mass_image (mul_inj hp.pos), mass_image (mul_inj hp.pos)] at h
  unfold mass
  rw [Set.indicator_indicator, Set.indicator_indicator, Set.inter_comm _ (alt I p q),
    Set.inter_comm _ (lost I p q)]
  exact h

theorem exchange_gain (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (hi : IdealOK I)
    (ho : Optimal w I) (hp : p.Prime) (hq : q.Prime) :
    mass (w ∘ (q * ·)) (lost I p q) ≤ mass (w ∘ (q * ·)) (alt I p q) := by
  have hd : Disjoint I ((q * ·) '' alt I p q) := by
    apply disjoint_left.mpr
    rintro _ i ⟨u,hu,rfl⟩
    exact hu.2 i
  have h := opt_add hw hn ho hd (add_ok hi hq p) (add_gain hi hp hq)
  rwa [mass_image (mul_inj hq.pos),mass_image (mul_inj hq.pos)] at h
end Whole
end ModuleChanges

/-! ## RankCounts -/
section ModuleRankCounts
open Set
namespace Whole.Rank
variable {s h : ℝ} {I D E : Set ℕ} {N p n x : ℕ}

def primeRange (L : ℕ) := (Finset.range L).filter Nat.Prime

theorem count_sum (n : ℕ) :
    (∑ p ∈ n.primeFactorsList.toFinset, (n.factorization p : ℝ)) = rank n := by
  simp only [← Nat.primeFactorsList_count_eq, ← Nat.cast_sum, List.sum_toFinset_count_eq_length, rank]

theorem count_le (n : ℕ) (S : Finset ℕ) : (∑ p ∈ S, (n.factorization p : ℝ)) ≤ rank n := by
  rw [← count_sum]
  let T := n.primeFactorsList.toFinset
  have e : (∑ p ∈ T, (n.factorization p : ℝ)) = ∑ p ∈ S ∪ T, (n.factorization p : ℝ) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro p _ h
    simp only [T, List.mem_toFinset] at h
    simp [← Nat.primeFactorsList_count_eq, List.count_eq_zero_of_not_mem h]
  rw [show n.primeFactorsList.toFinset = T from rfl, e]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; positivity)

theorem count_eq (hn : n ≠ 0) {L : ℕ} (lt : n < L) :
    (∑ p ∈ primeRange L, (n.factorization p : ℝ)) = rank n := by
  rw [← count_sum]
  symm
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨pp,dvd⟩ := (Nat.mem_primeFactorsList hn).mp (List.mem_toFinset.mp hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dvd).trans_lt lt),pp⟩
  · intro p _ h
    rw [List.mem_toFinset] at h
    simp [← Nat.primeFactorsList_count_eq,List.count_eq_zero_of_not_mem h]

def charge (s h : ℝ) (E : Set ℕ) (n p : ℕ) : ℝ :=
    (n.factorization p : ℝ) * (E.indicator (wt s h) n / rank n)

theorem charge_nn (s : ℝ) (hh : 0 ≤ h) (E : Set ℕ) (n p : ℕ) : 0 ≤ charge s h E n p :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (indicator_nonneg (fun i _ => wt_nonneg s hh i) _) (Nat.cast_nonneg _))

theorem charge_eq (s h : ℝ) (he : ∀ n ∈ E, n ≠ 0 ∧ 0 < rank n) {L : ℕ} (lt : n < L) :
    E.indicator (wt s h) n = ∑ p ∈ primeRange L, charge s h E n p := by
  unfold charge
  rw [← Finset.sum_mul]
  by_cases en : n ∈ E
  · obtain ⟨hn,hr⟩ := he n en
    rw [count_eq hn lt,mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (rank n : ℝ) ≠ 0)]
  simp [en]

theorem charge_col (s : ℝ) (hh : 0 ≤ h) (E : Set ℕ) (L : ℕ) (hp : p.Prime) :
    ∑ n ∈ Finset.range L, charge s h E n p ≤ ∑ x ∈ Finset.range L, charge s h E (p*x) p := by
  let S := Finset.range L
  let T := S.image (p * ·)
  let f := fun n => charge s h E n p
  have z : (∑ n ∈ S ∩ T, f n) = ∑ n ∈ S, f n := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn nt
    have nd : ¬ p ∣ n := by
      rintro ⟨x,rfl⟩
      apply nt
      have xl : x < L := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp.pos) (Finset.mem_range.mp hn)
      exact Finset.mem_inter.mpr ⟨hn, Finset.mem_image.mpr ⟨x,Finset.mem_range.mpr xl,rfl⟩⟩
    simp [f, charge, Nat.factorization_eq_zero_of_not_dvd nd]
  calc
    _ = ∑ n ∈ S ∩ T, f n := z.symm
    _ ≤ ∑ n ∈ T, f n := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun n _ _ => charge_nn s hh E n p)
    _ = _ := Finset.sum_image (mul_inj hp.pos).injOn
end Whole.Rank
end ModuleRankCounts

/-! ## TransportRatio -/
section ModuleTransportRatio
/-! Lemma 4, second part. The analytic input consists of coefficientwise limits
and the Euler and weighted Euler identities for the unsigned coefficients. -/

namespace Whole.Transport

/-- Differentiating one variable creates a second copy of that variable. -/
lemma geo_partial (f : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => geo y f (n+1)) (geo x (geo x f) n) x := by
  induction n with
  | zero =>
    simp only [geo]
    simpa using (((hasDerivAt_id' x).mul_const (f 0)).const_add (f 1))
  | succ n ih =>
    have h := (((hasDerivAt_id' x).fun_mul ih).const_add (f (n+2)))
    rw [one_mul] at h
    exact h

lemma duplicate_det (f : ℕ → ℝ) (x : ℝ) (j : ℕ) :
    geo x f (j+1) * f (j+1) - f (j+2) * geo x f j =
    geo x f (j+1) * geo x f (j+1) - geo x f j * geo x f (j+2) := by
  simp only [geo]
  ring

theorem gap_partial_nonneg {f : ℕ → ℝ} (hf : CoeffLimit f)
    {x : ℝ} (hx : 0 < x ∧ x < 1) {g : ℕ} (hg : 0 < g) (j : ℕ) :
    0 ≤ geo x (gap g f) (j+1) * gap g f (j+1) -
      gap g f (j+2) * geo x (gap g f) j := by
  rw [duplicate_det, ← gap_geo]
  exact sub_nonneg.mpr ((hf.geo hx).gap_turan hg j)

theorem ratio_partial {f : ℕ → ℝ} (hf : CoeffLimit f)
    {x : ℝ} (hx : 0 < x ∧ x < 1) {g : ℕ} (hg : 0 < g) (j : ℕ)
    (hn : gap g (geo x f) (j+1) ≠ 0) :
    ∃ d, HasDerivAt (fun y => gap g (geo y f) (j+2) / gap g (geo y f) (j+1)) d x ∧
    0 ≤ d := by
  simp only [gap_geo] at hn ⊢
  refine ⟨_, (geo_partial (gap g f) x (j+1)).div (geo_partial (gap g f) x j) hn, ?_⟩
  refine div_nonneg ?_ (sq_nonneg _)
  simpa only [gap_geo] using gap_partial_nonneg (hf.geo hx) hx hg j

def part (f : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => geo x f j

lemma part_gap (f : ℕ → ℝ) (g : ℕ) (x : ℝ) (j : ℕ) :
    part (gap g f) x (g+j) = part f x (g+j) - part f x j := by
  cases j with
  | zero =>
    cases g with
    | zero => simp [part]
    | succ g => simp [part, ← gap_geo, gap, shift]
  | succ j =>
    rw [← Nat.add_assoc, part, part, part, ← gap_geo, gap_add]

/-- At t, x i is the weight of variable i, and w i is its logarithmic rate of decay.
For the paper, x p = p^(-t) and w p = log p. -/
structure EulerData {ι : Type*} (F : ℝ → ℕ → ℝ) (x w : ι → ℝ) (M t : ℝ) : Prop where
  hx : ∀ i, 0 < x i ∧ x i < 1
  hw : ∀ i, M ≤ w i
  lim : CoeffLimit (F t)
  euler : ∀ j, HasSum (fun i => x i * part (F t) (x i) j) ((j:ℝ) * F t j)
  deriv : ∀ j, ∃ d, HasDerivAt (fun u => F u j) d t ∧
    HasSum (fun i => -(w i) * (x i * part (F t) (x i) j)) d

variable {ι : Type*} {F : ℝ → ℕ → ℝ} {x w : ι → ℝ} {M t b : ℝ}

lemma EulerData.gap_euler (h : EulerData F x w M t) (g j : ℕ) :
    HasSum (fun i => x i * part (gap g (F t)) (x i) (g+j))
      (((g+j : ℕ) : ℝ) * F t (g+j) - (j:ℝ) * F t j) := by
  exact ((h.euler _).sub (h.euler _)).congr_fun (fun i => by rw [part_gap, mul_sub])

lemma EulerData.gap_deriv (h : EulerData F x w M t) (g j : ℕ) :
    ∃ d, HasDerivAt (fun u => gap g (F u) (g+j)) d t ∧
      HasSum (fun i => -(w i) * (x i * part (gap g (F t)) (x i) (g+j))) d := by
  obtain ⟨d,hd,sd⟩ := h.deriv (g+j)
  obtain ⟨e,he,se⟩ := h.deriv j
  refine ⟨d-e, by simp only [gap_add]; exact hd.sub he, ?_⟩
  exact (sd.sub se).congr_fun (fun i => by rw [part_gap, mul_sub, mul_sub])

/-- Euler's identity after clearing the denominator of the quotient. -/
lemma euler_cross {f : ℕ → ℝ} (hl : LC f) (g j : ℕ) :
    gap g f (g+(j+1)) * gap g f (g+j) ≤
      (((g+(j+1) : ℕ) : ℝ) * f (g+(j+1)) - ((j+1 : ℕ):ℝ) * f (j+1)) * gap g f (g+j) -
      gap g f (g+(j+1)) * (((g+j : ℕ) : ℝ) * f (g+j) - (j:ℝ) * f j) := by
  simp only [gap_add]
  simp only [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc]
  have hh := mul_le_mul_of_nonneg_left (hl j (g+j) (by omega)) (Nat.cast_nonneg (α := ℝ) g)
  linarith

lemma weighted_cross {z y : ℝ} {c d : ι → ℝ} {c₀ d₀ c₁ d₁ : ℝ}
    (hw : ∀ i, M ≤ w i) (hM : 0 ≤ M)
    (hc : HasSum c c₀) (hd : HasSum d d₀)
    (hc' : HasSum (fun i => -(w i) * c i) c₁)
    (hd' : HasSum (fun i => -(w i) * d i) d₁)
    (hp : ∀ i, 0 ≤ c i * y - z * d i)
    (he : z * y ≤ c₀ * y - z * d₀) :
    c₁ * y - z * d₁ ≤ -M * (z * y) := by
  refine le_trans ?_ (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hM))
  apply hasSum_le _ ((hc'.mul_right y).sub (hd'.mul_left z))
    (((hc.mul_right y).sub (hd.mul_left z)).mul_left (-M))
  intro i
  linarith [mul_nonneg (sub_nonneg.mpr (hw i)) (hp i)]

lemma EulerData.ratio_bound (h : EulerData F x w M t) (hM : 0 ≤ M)
    {g : ℕ} (hg : 0 < g) (j : ℕ)
    (hn : gap g (F t) (g+j) ≠ 0) :
    ∃ d, HasDerivAt (fun u => gap g (F u) (g+(j+1)) / gap g (F u) (g+j)) d t ∧
      d ≤ -M * (gap g (F t) (g+(j+1)) / gap g (F t) (g+j)) := by
  obtain ⟨d,hd,hds⟩ := h.gap_deriv g (j+1)
  obtain ⟨e,he,hes⟩ := h.gap_deriv g j
  refine ⟨_, hd.div he hn, ?_⟩
  apply (div_le_iff₀ (sq_pos_of_ne_zero hn)).mpr
  refine (weighted_cross h.hw hM (h.gap_euler g (j+1)) (h.gap_euler g j) hds hes
    ?_ (euler_cross h.lim.lc g j)).trans_eq ?_
  · intro i
    have hpp := gap_partial_nonneg h.lim (h.hx i) hg (g+j-1)
    rw [show g+j-1+1 = g+j by omega, show g+j-1+2 = g+(j+1) by omega] at hpp
    have heq : ∀ n, 0 < n → part (gap g (F t)) (x i) n = geo (x i) (gap g (F t)) (n-1) := by
      intro n hn'
      cases n with
      | zero => omega
      | succ => rfl
    rw [heq _ (by omega), heq _ (by omega), show g+(j+1)-1 = g+j by omega]
    linarith [mul_nonneg (h.hx i).1.le hpp]

  · field_simp

def ratio (F : ℝ → ℕ → ℝ) (g j : ℕ) (u : ℝ) :=
  gap g (F u) (g+(j+1)) / gap g (F u) (g+j)

lemma EulerData.scaled_ratio_neg (h : EulerData F x w M t) (hM : 0 ≤ M)
    (hb : b < M) {g : ℕ} (hg : 0 < g) (j : ℕ) (hp : 0 < ratio F g j t) :
    ∃ d, HasDerivAt (fun u => Real.exp (b*u) * ratio F g j u) d t ∧ d < 0 := by
  have hn : gap g (F t) (g+j) ≠ 0 := by
    intro hzero
    simp [ratio, hzero] at hp
  obtain ⟨d,hd,hd'⟩ := h.ratio_bound hM hg j hn
  refine ⟨_, (((hasDerivAt_id' t).const_mul b).exp.fun_mul hd), ?_⟩
  change Real.exp (b*t) * (b*1) * ratio F g j t + Real.exp (b*t) * d < 0
  have hlt : d < -b * ratio F g j t := hd'.trans_lt (mul_lt_mul_of_pos_right (neg_lt_neg hb) hp)
  linarith [mul_lt_mul_of_pos_left hlt (Real.exp_pos (b*t))]

/-- Both the interval before the first zero and that after the second
are covered, since only positivity of the ratio is used. -/
theorem scaled_ratio_strictAntiOn {S : Set ℝ} (hS : Convex ℝ S)
    {X : ℝ → ι → ℝ} (h : ∀ t ∈ S, EulerData F (X t) w M t)
    (hM : 0 ≤ M) (hb : b < M) {g : ℕ} (hg : 0 < g) (j : ℕ)
    (hp : ∀ t ∈ S, 0 < ratio F g j t) :
    StrictAntiOn (fun t => Real.exp (b*t) * ratio F g j t) S := by
  apply strictAntiOn_of_deriv_neg hS
  · intro t ht
    obtain ⟨_,hd,_⟩ := (h t ht).scaled_ratio_neg hM hb hg j (hp t ht)
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ S := interior_subset ht
    obtain ⟨_,hd,hn⟩ := (h t ht').scaled_ratio_neg hM hb hg j (hp t ht')
    exact hd.deriv.trans_lt hn

lemma EulerData.unsigned_bound (h : EulerData F x w M t) (hM : 0 ≤ M)
    (j : ℕ) (hf : 0 < F t j) :
    ∃ d, HasDerivAt (fun u => F u (j+1) / F u j) d t ∧
      d ≤ -M * (F t (j+1) / F t j) := by
  obtain ⟨d,hd,hds⟩ := h.deriv (j+1)
  obtain ⟨e,he,hes⟩ := h.deriv j
  refine ⟨_, hd.div he hf.ne', ?_⟩
  apply (div_le_iff₀ (sq_pos_of_ne_zero hf.ne')).mpr
  refine (weighted_cross (z := F t (j+1)) (y := F t j) h.hw hM
    (h.euler (j+1)) (h.euler j) hds hes ?_ ?_).trans_eq ?_
  · intro i
    have hp : 0 ≤ part (F t) (x i) (j+1) * F t j -
        F t (j+1) * part (F t) (x i) j := by
      cases j with
      | zero => simp [part, geo, mul_nonneg hf.le hf.le]
      | succ j =>
        rw [part, part, duplicate_det, sub_nonneg]
        exact (h.lim.geo (h.hx i)).lc j (j+1) (by omega)
    linarith [mul_nonneg (h.hx i).1.le hp]
  · rw [Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  · field_simp

theorem unsigned_strictAntiOn {S : Set ℝ} (hS : Convex ℝ S)
    {X : ℝ → ι → ℝ} (h : ∀ t ∈ S, EulerData F (X t) w M t)
    (hM : 0 < M) (hp : ∀ t ∈ S, ∀ j, 0 < F t j)
    (j g : ℕ) (hg : 0 < g) :
    StrictAntiOn (fun t => F t (g+j) / F t j) S := by
  have hstep : ∀ n, StrictAntiOn (fun t => F t (n+1) / F t n) S := by
    intro n
    apply strictAntiOn_of_deriv_neg hS
    · intro t ht
      obtain ⟨_,hd,_⟩ := (h t ht).unsigned_bound hM.le n (hp t ht _)
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ S := interior_subset ht
      obtain ⟨_,hd,hn⟩ := (h t ht').unsigned_bound hM.le n (hp t ht' _)
      rw [hd.deriv]
      exact hn.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos hM) (div_pos (hp _ ht' _) (hp _ ht' _)))
  induction g, hg using Nat.le_induction with
  | base =>
    rw [show (fun t => F t (1+j) / F t j) = (fun t => F t (j+1) / F t j) by simp [Nat.add_comm]]
    exact hstep j
  | succ g _ ih =>
    intro u hu v hv huv
    have hmul := mul_lt_mul_of_pos_right (hstep (g+j) hu hv huv)
      (div_pos (hp v hv (g+j)) (hp v hv j))
    have h' := hmul.trans (mul_lt_mul_of_pos_left (ih hu hv huv)
      (div_pos (hp u hu (g+j+1)) (hp u hu (g+j))))
    rw [div_mul_div_cancel₀ (hp v hv (g+j)).ne', div_mul_div_cancel₀ (hp u hu (g+j)).ne'] at h'
    simpa [Nat.succ_add] using h'

end Whole.Transport
end ModuleTransportRatio

/-! ## EulerRows -/
section ModuleEulerRows
namespace Whole
open Set Transport

def Q (m : ℕ) := {p : ℕ | p.Prime ∧ m ≤ p}
abbrev Qp (m : ℕ) := ↥(Q m)
def X (m : ℕ) (t : ℝ) (p : Qp m) : ℝ := (p.val:ℝ)^(-t)
def rate (m : ℕ) (p : Qp m) : ℝ := Real.log p.val

lemma factor_log {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, Real.log p * (n.factorization p:ℝ) = Real.log n := by
  have eq : ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) = n := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn
  have nz : ∀ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) ≠ 0 :=
    fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)
  have e := Real.log_prod nz
  rw [eq] at e
  simpa only [Real.log_pow,mul_comm] using e.symm

lemma switch_nonneg {α β : Type} {f : α → β → ℝ} {a : α → ℝ} {b : β → ℝ} {z : ℝ}
    (nn : ∀ i j, 0 ≤ f i j) (ha : ∀ i, HasSum (f i) (a i))
    (hb : ∀ j, HasSum (fun i => f i j) (b j)) (hs : HasSum a z) : HasSum b z := by
  have hf : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => nn p.1 p.2)).2 ⟨fun i => (ha i).summable, ?_⟩
    exact hs.summable.congr fun i => (ha i).tsum_eq.symm
  have he : b = fun j => ∑' i, f i j := funext fun j => (hb j).tsum_eq.symm
  rw [he]
  apply (show Summable (fun j => ∑' i, f i j) from hf.prod_symm.prod).hasSum_iff.mpr
  rw [hf.tsum_comm]
  exact (tsum_congr fun i => (ha i).tsum_eq).trans hs.tsum_eq

variable {m j : ℕ} {t : ℝ}
def term (m j : ℕ) (t : ℝ) (q : ℕ → ℝ) (n : ℕ) (p : Qp m) :=
  q p.val * ((n.factorization p.val:ℝ) * raw m j n t)

lemma term_sum (m j : ℕ) (t : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    HasSum (term m j t q n)
      ((∑ p ∈ n.primeFactors, q p * (n.factorization p:ℝ)) * raw m j n t) := by
  by_cases hn : n ∈ rough m j
  · let f (p : ℕ) := q p * ((n.factorization p:ℝ) * raw m j n t)
    have z (p : ℕ) (hp : p ∉ n.primeFactors) : f p = 0 := by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [f,hp]
    have ss : Function.support f ⊆ Q m := by
      intro p hp
      have pm := Nat.mem_primeFactors.mp (show p ∈ n.primeFactors from by
        by_contra h; exact hp (z p h))
      exact ⟨pm.1,hn.2 p pm.1 pm.2.1⟩
    rw [Finset.sum_mul]
    simp only [mul_assoc]
    exact (hasSum_subtype_iff_of_support_subset ss).2 (hasSum_sum_of_ne_finset_zero z)
  have eq : term m j t q n = fun _ => 0 := by ext p; simp [term,raw,hn]
  rw [eq]
  simp [raw,hn]

lemma euler_switch (j : ℕ)
    (hpart : ∀ p : Qp m, HasSum (fun n : ℕ => (n.factorization p.val:ℝ) * raw m j n t)
      (X m t p * part (P m t) (X m t p) j)) (q : ℕ → ℝ) (hq : ∀ p, 0 ≤ q p)
    {z : ℝ} (hs : HasSum (fun n : ℕ => (∑ p ∈ n.primeFactors, q p * (n.factorization p:ℝ)) *
        raw m j n t) z) :
    HasSum (fun p : Qp m => q p.val * (X m t p * part (P m t) (X m t p) j)) z :=
  switch_nonneg (f := term m j t q)
    (fun _ _ => mul_nonneg (hq _) (mul_nonneg (Nat.cast_nonneg _) (raw_nn ..)))
    (term_sum m j t q) (fun p => (hpart p).mul_left _) hs
end Whole
end ModuleEulerRows

/-! ## PureBasic -/
section ModulePureBasic
namespace Whole

variable {m : ℕ} {t : ℝ}

theorem P_pos (ht : 1 < t) (j : ℕ) : 0 < P m t j := by
  obtain ⟨p,hmp,hp⟩ := Nat.exists_infinite_primes m
  have h : p^j ∈ rough m j := by
    have h := Last.rough_pow hp j
    exact ⟨h.1, fun q hq hd => hmp.trans (h.2 q hq hd)⟩
  have hs := Real.summable_nat_rpow.mpr (show -t < -1 by linarith)
  refine (hs.indicator (rough m j)).tsum_pos ?_ (p^j) ?_
  · intro n
    exact Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  rw [Set.indicator_of_mem h]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos _)) _

theorem P_zero (m : ℕ) (t : ℝ) : P m t 0 = 1 := by
  have h1 : 1 ∈ rough m 0 := by
    refine ⟨⟨one_ne_zero,by simp [rank]⟩,fun p hp hd => ?_⟩
    exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  unfold P mass
  rw [tsum_eq_single 1]
  · simp [h1]
  intro n hn
  exact Set.indicator_of_notMem (fun h => hn (Last.one_of_rank h.1)) _

theorem P_summable (ht : 1 < t) : Summable (P m t) := by
  let F (x : ℕ × ℕ) := (rough m x.2).indicator (fun n : ℕ => (n:ℝ)^(-t)) x.1
  have hn : 0 ≤ F := fun _ =>
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hz (n j : ℕ) (h : j ≠ rank n) : F (n,j) = 0 :=
    Set.indicator_of_notMem (fun hx => h hx.1.2.symm) _
  have h : Summable F := by
    apply (summable_prod_of_nonneg hn).mpr
    constructor
    · intro n
      exact summable_of_ne_finset_zero (s := {rank n}) (fun j hj => hz n j (by simpa using hj))
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun j => hn (n,j))) ?_
      (Real.summable_nat_rpow.mpr (show -t < -1 by linarith))
    intro n
    rw [tsum_eq_single (rank n) (hz n)]
    by_cases he : n ∈ rough m (rank n)
    · simp [F,he]
    simpa [F,he] using Real.rpow_nonneg (Nat.cast_nonneg n) (-t)
  exact h.prod_symm.prod

theorem prime_pow_unit {p : ℕ} (ht : 1 < t) (hp : p.Prime) :
    0 < (p:ℝ)^(-t) ∧ (p:ℝ)^(-t) < 1 :=
  ⟨Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)⟩

end Whole
end ModulePureBasic

/-! ## PureLimit -/
section ModulePureLimit
/-! Finite Euler products for the rough layers, followed by passage to
the limit under the summable majorant n^(-t). -/

open Filter Topology
namespace Whole
open Transport

variable {A : Set ℕ} {m p n j : ℕ} {t : ℝ}

private def words (A : Set ℕ) (j : ℕ) : Set ℕ :=
  {n | n ∈ layer j ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ A}

private def pure (A : Set ℕ) (t : ℝ) (j : ℕ) :=
  mass (fun n : ℕ => (n:ℝ)^(-t)) (words A j)

private lemma pure_zero (A : Set ℕ) (t : ℝ) : pure A t 0 = 1 := by
  have h1 : 1 ∈ words A 0 :=
    ⟨⟨one_ne_zero,by simp [rank]⟩,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  unfold pure mass
  rw [tsum_eq_single 1]
  · simp [h1]
  intro n hn
  exact Set.indicator_of_notMem (fun h => hn (Last.one_of_rank h.1)) _

private lemma words_cons (hp : p.Prime) (j : ℕ) (A : Set ℕ) :
    words (insert p A) (j+1) =
      words A (j+1) ∪ (fun x => p*x) '' words (insert p A) j := by
  ext n
  constructor
  · intro h
    by_cases hd : p ∣ n
    · obtain ⟨x,rfl⟩ := hd
      have hx := right_ne_zero_of_mul h.1.1
      have hr := h.1.2
      rw [Last.rank_prime hp hx] at hr
      exact Or.inr ⟨x,⟨⟨hx,by omega⟩,fun q hq hqx =>
        h.2 q hq (dvd_trans hqx (Nat.dvd_mul_left ..))⟩,rfl⟩
    left
    refine ⟨h.1,fun q hq hqn => ?_⟩
    rcases h.2 q hq hqn with e|e
    · exact (hd (e ▸ hqn)).elim
    exact e
  rintro (h|⟨x,hx,rfl⟩)
  · exact ⟨h.1,fun q hq hqn => Or.inr (h.2 q hq hqn)⟩
  refine ⟨⟨mul_ne_zero hp.ne_zero hx.1.1,by rw [Last.rank_prime hp hx.1.1,hx.1.2]⟩,?_⟩
  intro q hq hqp
  rcases hq.dvd_mul.mp hqp with e|e
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp e)
  exact hx.2 q hq e

private lemma pure_insert (ht : 1 < t) (hp : p.Prime) (h : p ∉ A) :
    pure (insert p A) t = geo ((p:ℝ)^(-t)) (pure A t) := by
  have hs := Real.summable_nat_rpow.mpr (show -t < -1 by linarith)
  have inj : Function.Injective (fun x => p*x) := fun _ _ e => Nat.mul_left_cancel hp.pos e
  funext j
  induction j with
  | zero => simp only [geo,pure_zero]
  | succ j ih =>
    have hd : Disjoint (words A (j+1)) ((fun x => p*x) '' words (insert p A) j) := by
      apply Set.disjoint_left.mpr
      rintro _ ha ⟨x,_,rfl⟩
      exact h (ha.2 p hp (Nat.dvd_mul_right ..))
    rw [geo, ← ih]
    unfold pure
    rw [words_cons hp, mass_union hs hd, mass_image inj]
    congr 1
    unfold mass
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    by_cases hx : x ∈ words (insert p A) j
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
      simp only [Function.comp_apply,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    simp [hx]

theorem P_head (hm : m.Prime) (ht : 1 < t) :
    P m t = geo ((m:ℝ)^(-t)) (P (m+1) t) := by
  have e : Set.Ici m = insert m (Set.Ici (m+1)) := by
    ext n
    simp only [Set.mem_Ici,Set.mem_insert_iff]
    omega
  change pure (Set.Ici m) t = geo _ (pure (Set.Ici (m+1)) t)
  rw [e, pure_insert ht hm (by simp)]

private lemma pure_list (ht : 1 < t) (l : List ℕ) (hd : l.Nodup)
    (hp : ∀ p ∈ l, Nat.Prime p) :
    coeff (l.map (fun n : ℕ => (n:ℝ)^(-t))) = pure {p | p ∈ l} t := by
  induction l with
  | nil =>
    funext j
    cases j with
    | zero => simp [pure_zero]
    | succ j =>
      have hz : words {p | p ∈ ([] : List ℕ)} (j+1) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro n h
        obtain ⟨p,a,hp,e,_⟩ := Last.split_rank h.1
        exact List.not_mem_nil (h.2 p hp ⟨a,e⟩)
      rw [pure,hz]
      simp [mass,coeff,unitSeq]
  | cons p l ih =>
    have h := List.nodup_cons.mp hd
    have e : {q | q ∈ p :: l} = insert p {q | q ∈ l} := by ext; simp
    rw [List.map_cons,coeff,e,pure_insert ht (hp p (by simp)) h.1,
      ih h.2 (fun q hq => hp q (by simp [hq]))]

/-- Each alphabet contains the primes q with m ≤ q ≤ b+n for a fixed
prime b ≥ m. Every fixed positive integer only needs a finite alphabet. -/
theorem P_limit (ht : 1 < t) : CoeffLimit (P m t) := by
  obtain ⟨b,hmb,hb⟩ := Nat.exists_infinite_primes m
  let S (N : ℕ) := (Finset.range (b+N+1)).filter (fun q => q.Prime ∧ m ≤ q)
  let L (N : ℕ) := (S N).toList
  let A (N : ℕ) := {q | q ∈ L N}
  let w (n : ℕ) := (n:ℝ)^(-t)
  have mem (q N : ℕ) : q ∈ L N ↔ q < b+N+1 ∧ q.Prime ∧ m ≤ q := by
    simp [L,S]
  have hl (N : ℕ) : ∀ q ∈ L N, Nat.Prime q := fun q hq => ((mem q N).mp hq).2.1
  refine ⟨fun N => (L N).map w,?_,?_,?_⟩
  · intro N e
    have h : w b ∈ (L N).map w := List.mem_map.mpr
      ⟨b,(mem b N).mpr ⟨by omega,hb,hmb⟩,rfl⟩
    simp [e] at h
  · intro N x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact prime_pow_unit ht (hl N q hq)
  intro i
  have hs : Summable w := Real.summable_nat_rpow.mpr (by linarith)
  have eq (N : ℕ) : coeff ((L N).map w) i = pure (A N) t i :=
    congrFun (pure_list ht (L N) (S N).nodup_toList (hl N)) i
  simp only [eq]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun N => (words (A N) i).indicator w) (g := (rough m i).indicator w) hs ?_ ?_
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with N hN
    have he : n ∈ words (A N) i ↔ n ∈ rough m i := by
      constructor
      · exact fun h => ⟨h.1,fun q hq hd => ((mem q N).mp (h.2 q hq hd)).2.2⟩
      intro h
      refine ⟨h.1,fun q hq hd => (mem q N).mpr ⟨?_,hq,h.2 q hq hd⟩⟩
      have hqn := Nat.le_of_dvd (Nat.pos_of_ne_zero h.1.1) hd
      omega
    by_cases h : n ∈ rough m i
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mpr h)]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt he.mp h)]
  refine Eventually.of_forall (fun N n => ?_)
  have hn : 0 ≤ w n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h : n ∈ words (A N) i
  · simp [h, Real.norm_of_nonneg hn]
  simpa [h] using hn

end Whole
end ModulePureLimit

/-! ## PurePart -/
section ModulePurePart
/-! The contribution of a fixed prime to the homogeneous Euler identity.
After removing p, its multiplicity decreases by one. -/
namespace Whole
open Transport

variable {p m j : ℕ} {t : ℝ}

private lemma part_succ (f : ℕ → ℝ) (x : ℝ) (j : ℕ) :
    part f x (j+1) = f j + x * part f x j := by
  cases j <;> simp [part,geo]

private lemma rough_prod (hp : p.Prime) (hmp : m ≤ p) (n : ℕ) :
    p*n ∈ rough m (j+1) ↔ n ∈ rough m j := by
  refine ⟨fun h => ?_, Last.rough_mul hp hmp⟩
  have hn := right_ne_zero_of_mul h.1.1
  have hr := h.1.2
  rw [Last.rank_prime hp hn] at hr
  exact ⟨⟨hn, by omega⟩,fun q hq hd => h.2 q hq (dvd_trans hd (Nat.dvd_mul_left ..))⟩

theorem P_part (ht : 1 < t) (hp : p.Prime) (hmp : m ≤ p) (j : ℕ) :
    HasSum (fun n : ℕ => (n.factorization p:ℝ) *
      (rough m j).indicator (fun k : ℕ => (k:ℝ)^(-t)) n)
      ((p:ℝ)^(-t) * Transport.part (P m t) ((p:ℝ)^(-t)) j) := by
  induction j with
  | zero =>
    rw [part,mul_zero]
    apply hasSum_zero.congr_fun
    intro n
    by_cases hn : n ∈ rough m 0
    · rw [Last.one_of_rank hn.1]
      simp
    simp [hn]
  | succ j ih =>
    have hs := Real.summable_nat_rpow.mpr (show -t < -1 by linarith)
    have hP : HasSum ((rough m j).indicator (fun k : ℕ => (k:ℝ)^(-t))) (P m t j) :=
      (hs.indicator (rough m j)).hasSum
    have inj : Function.Injective (fun n => p*n) := fun _ _ e => Nat.mul_left_cancel hp.pos e
    rw [part_succ, ← inj.hasSum_iff]
    · apply ((hP.add ih).mul_left ((p:ℝ)^(-t))).congr_fun
      intro n
      simp only [Function.comp_apply]
      by_cases hn : n ∈ rough m j
      · rw [Set.indicator_of_mem hn, Set.indicator_of_mem ((rough_prod hp hmp n).mpr hn)]
        rw [Nat.factorization_mul hp.ne_zero hn.1.1,Finsupp.add_apply,hp.factorization_self,
          Nat.cast_add,Nat.cast_one,Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        ring
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem (mt (rough_prod hp hmp n).mp hn)]
      simp
    intro n h
    have hnd : ¬ p ∣ n := by rintro ⟨x,e⟩; exact h ⟨x,e.symm⟩
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]

end Whole
end ModulePurePart

/-! ## TransportKernel -/
section ModuleTransportKernel
open Set
namespace Whole.Transport

structure Drops (f : ℝ → ℝ) (a : ℝ) : Prop where
  start : 1 < a
  root : f a = 0
  pos : ∀ t, 1 < t → t < a → 0 < f t
  neg : ∀ t, a < t → f t < 0

def scaled (f g : ℝ → ℝ) (b t : ℝ) := Real.exp (b*t) * (f t / g t)

structure OrderedDrops (f g : ℝ → ℝ) (a z b : ℝ) : Prop where
  high : Drops f a
  low : Drops g z
  earlier : a < z
  left : StrictAntiOn (scaled f g b) (Ioo 1 a)
  right : StrictAntiOn (scaled f g b) (Ioi z)

def diffAt (F : ℝ → ℕ → ℝ) (g j : ℕ) (t : ℝ) := gap g (F t) (g+j)

variable {ι : Type*} {F : ℝ → ℕ → ℝ} {w : ι → ℝ} {M a z b : ℝ}
  {X : ℝ → ι → ℝ} {g : ℕ}

/-- A head variable and a positive tail give strictly decreasing consecutive ratios. -/
lemma strict_lc_head {x : ℝ} (hx : 0 < x) {f : ℕ → ℝ} (hf : CoeffLimit f)
    (hp : ∀ j, 0 < f j) : StrictAnti (fun j => geo x f (j+1) / geo x f j) := by
  have hp' : ∀ j, 0 < geo x f j := by
    intro j
    induction j with
    | zero => exact hp _
    | succ j ih => exact add_pos (hp _) (mul_pos hx ih)
  apply strictAnti_nat_of_succ_lt
  intro i
  apply (div_lt_div_iff₀ (hp' _) (hp' _)).mpr
  rw [mul_comm _ (geo x f i)]
  exact sub_pos.mp ((mul_pos (mul_pos (pow_pos hx _) (hp 0)) (hp _)).trans_le
    (geo_turan hx hf.lc i))

lemma drops_at_root (he : ∀ t ∈ Ioi 1, EulerData F (X t) w M t) (hM : 0 < M)
    (hp : ∀ t ∈ Ioi 1, ∀ j, 0 < F t j)
    (hg : 0 < g) (j : ℕ) (ha : 1 < a) (hr : diffAt F g j a = 0) :
    Drops (diffAt F g j) a := by
  have hanti := unsigned_strictAntiOn (convex_Ioi _) he hM hp j g hg
  have h1 : F a (g+j) / F a j = 1 := by
    rw [diffAt, gap_add, sub_eq_zero] at hr
    exact (div_eq_one_iff_eq (hp a ha j).ne').mpr hr
  refine ⟨ha,hr,?_,?_⟩
  · intro t ht hta
    have h := hanti (a := t) (b := a) ht ha hta
    dsimp only at h
    rw [h1, one_lt_div (hp t ht j)] at h
    rw [diffAt, gap_add]
    exact sub_pos.mpr h
  · intro t ht
    have h := hanti (a := a) (b := t) ha (ha.trans ht) ht
    dsimp only at h
    rw [h1, div_lt_one (hp t (ha.trans ht) j)] at h
    rw [diffAt, gap_add]
    exact sub_neg.mpr h

theorem ordered_of_roots (he : ∀ t ∈ Ioi 1, EulerData F (X t) w M t) (hM : 0 < M)
    (hb : b < M) (hp : ∀ t ∈ Ioi 1, ∀ j, 0 < F t j)
    (hg : 0 < g) (j : ℕ)
    (ha : 1 < a) (hra : diffAt F g (j+1) a = 0)
    (hz : 1 < z) (hrz : diffAt F g j z = 0)
    (hs : StrictAnti (fun n => F z (n+1) / F z n)) :
    OrderedDrops (diffAt F g (j+1)) (diffAt F g j) a z b := by
  have hA := drops_at_root he hM hp hg (j+1) ha hra
  have hZ := drops_at_root he hM hp hg j hz hrz
  have haz : a < z := by
    have h := hs (show j < g+j by omega)
    rw [diffAt, gap_add, sub_eq_zero] at hrz
    dsimp only at h
    rw [hrz, div_lt_div_iff_of_pos_right (hp z hz j)] at h
    have hneg : diffAt F g (j+1) z < 0 := by
      rw [diffAt, gap_add, ← Nat.add_assoc]
      exact sub_neg.mpr h
    rcases lt_trichotomy a z with hlt|heq|hgt
    · exact hlt
    · subst z
      exact (hneg.ne hra).elim
    · exact (hneg.not_ge (hA.pos z hz hgt).le).elim
  refine ⟨hA,hZ,haz,?_,?_⟩
  · exact scaled_ratio_strictAntiOn (convex_Ioo _ _) (fun t ht => he t ht.1) hM.le hb hg j
      (fun t ht => div_pos (hA.pos t ht.1 ht.2) (hZ.pos t ht.1 (ht.2.trans haz)))
  · exact scaled_ratio_strictAntiOn (convex_Ioi _)
      (fun t ht => he t (hz.trans ht)) hM.le hb hg j
      (fun t ht => div_pos_of_neg_of_neg (hA.neg t (haz.trans ht)) (hZ.neg t ht))

def kernel (f : ℝ → ℝ) (s h u : ℝ) := Real.exp (-h*u) * f (s+u)
def contrast (f g : ℝ → ℝ) (s h b u : ℝ) :=
  kernel f s h u - (f s / g s) * kernel g s (h+b) u

variable {f l : ℝ → ℝ} {s : ℝ}

lemma contrast_factor (f l : ℝ → ℝ) (s h b u : ℝ) (hu : l (s+u) ≠ 0) :
    contrast f l s h b u =
      Real.exp (-(h+b)*u-b*s) * l (s+u) * (scaled f l b (s+u) - scaled f l b s) := by
  unfold contrast kernel scaled
  have he1 : Real.exp (-h*u) = Real.exp (-(h+b)*u-b*s) * Real.exp (b*(s+u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp (-(h+b)*u) = Real.exp (-(h+b)*u-b*s) * Real.exp (b*s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he1, he2, mul_sub]
  congr 1
  · calc
      _ = Real.exp (-(h+b)*u-b*s) * Real.exp (b*(s+u)) *
          (f (s+u) / l (s+u) * l (s+u)) := by rw [div_mul_cancel₀ _ hu]
      _ = _ := by ring
  · ring

lemma OrderedDrops.contrast_neg (h : OrderedDrops f l a z b) (hs : 1 < s) (hsa : s < a)
    (r : ℝ) {u : ℝ} (hu : 0 < u) (hu' : s+u ≤ z) :
    contrast f l s r b u < 0 := by
  have hs' := hsa.trans h.earlier
  have hc := div_pos (h.high.pos s hs hsa) (h.low.pos s hs hs')
  rcases lt_trichotomy (s+u) a with hlt|heq|hgt
  · have hp := h.low.pos (s+u) (by linarith) (hlt.trans h.earlier)
    rw [contrast_factor f l _ _ _ _ hp.ne']
    exact mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos _) hp)
      (sub_neg.mpr (h.left ⟨hs,hsa⟩ ⟨by linarith,hlt⟩ (by linarith)))
  · unfold contrast kernel
    rw [heq, h.high.root, mul_zero, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hc (mul_pos (Real.exp_pos _)
      (h.low.pos a h.high.start h.earlier)))
  · have hl : 0 ≤ l (s+u) := by
      rcases hu'.eq_or_lt with h'|h'
      · rw [h',h.low.root]
      · exact (h.low.pos _ (by linarith) h').le
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg (Real.exp_pos _) (h.high.neg _ hgt)).trans_le
      (mul_nonneg hc.le (mul_nonneg (Real.exp_pos _).le hl)))

lemma OrderedDrops.contrast_rise (h : OrderedDrops f l a z b) (hs : 1 < s) (hsa : s < a)
    (r : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hp : 0 < contrast f l s r b u) :
    0 < contrast f l s r b v := by
  have hu' : z < s+u := lt_of_not_ge (fun h' => hp.not_ge (h.contrast_neg hs hsa r hu h').le)
  have hv' : z < s+v := by linarith
  have h₁ := h.low.neg (s+u) hu'
  have h₂ := h.low.neg (s+v) hv'
  rw [contrast_factor f l _ _ _ _ h₁.ne] at hp
  rw [contrast_factor f l _ _ _ _ h₂.ne]
  have hr : scaled f l b (s+u) < scaled f l b s := by
    by_contra! hnot
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg (Real.exp_pos _) h₁).le (sub_nonneg.mpr hnot))
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (Real.exp_pos _) h₂)
    (sub_neg.mpr ((h.right hu' hv' (by linarith)).trans hr))

end Whole.Transport
end ModuleTransportKernel

/-! ## Euler -/
section ModuleEuler
namespace Whole
open Set Transport
variable {m : ℕ} {t : ℝ}

lemma contribution (ht : 1 < t) (j : ℕ) (p : Qp m) :
    HasSum (fun n : ℕ => (n.factorization p.val:ℝ) * raw m j n t)
      (X m t p * part (P m t) (X m t p) j) :=
  P_part ht p.property.1 p.property.2 j

theorem pure_euler (hm : m.Prime) (ht : 1 < t) :
    EulerData (P m) (X m t) (rate m) (Real.log m) t := by
  refine ⟨fun p => prime_pow_unit ht p.property.1, fun p => ?_, P_limit ht, ?_, ?_⟩
  · exact Real.log_le_log (Nat.cast_pos.mpr hm.pos) (Nat.cast_le.mpr p.property.2)
  · intro j
    have hs : HasSum (fun n : ℕ => (∑ p ∈ n.primeFactors, (1:ℝ) * (n.factorization p:ℝ)) *
        raw m j n t) (j * P m t j) := by
      refine ((raw_sum m j ht).mul_left (j:ℝ)).congr_fun (fun n => ?_)
      by_cases e : n ∈ rough m j
      · simp only [one_mul,← Nat.toFinset_factors, Rank.count_sum, e.1.2]
      simp only [raw,indicator_of_notMem e,mul_zero]
    simpa only [one_mul] using euler_switch j (contribution ht j) (fun _ => 1) (fun _ => zero_le_one) hs
  intro j
  obtain ⟨d,hd,hl⟩ := P_deriv m j ht
  refine ⟨-d,hd,?_⟩
  have hs : HasSum (fun n : ℕ => (∑ p ∈ n.primeFactors, Real.log p * (n.factorization p:ℝ)) *
        raw m j n t) d := by
    refine hl.congr_fun (fun n => ?_)
    by_cases e : n ∈ rough m j
    · rw [factor_log e.1.1]
    simp only [raw,indicator_of_notMem e,mul_zero]
  simpa only [rate,neg_mul,Pi.neg_apply] using
    (euler_switch j (contribution ht j) (fun n => Real.log n) Real.log_natCast_nonneg hs).neg

theorem pure_strict (hm : m.Prime) (ht : 1 < t) :
    StrictAnti (fun j => P m t (j+1) / P m t j) := by
  rw [P_head hm ht]
  exact strict_lc_head (prime_pow_unit ht hm).1 (P_limit ht) (P_pos ht)

end Whole
end ModuleEuler

/-! ## RootsLower -/
section ModuleRootsLower
open Set Filter Topology
namespace Whole
open Transport
variable {m j g : ℕ} {t : ℝ}

lemma unbounded_primes (m : ℕ) (B : ℝ) :
    ∃ S : Finset (Qp m), B < ∑ p ∈ S, X m 1 p := by
  by_contra! c
  have hs : Summable (X m 1) :=
    summable_of_sum_le (fun p => (Real.rpow_nonneg (Nat.cast_nonneg _) _)) c
  have hq : Summable ((Q m).indicator (fun n : ℕ => (n:ℝ)^(-(1:ℝ)))) :=
    summable_subtype_iff_indicator.mp hs
  apply not_summable_one_div_on_primes
  apply hq.congr_atTop
  filter_upwards [eventually_ge_atTop m] with n hn
  by_cases hp : n.Prime <;> simp [Q,hp,hn,one_div,Real.rpow_neg_one]

lemma near_one (m : ℕ) (B : ℝ) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧ ∃ S : Finset (Qp m), B < ∑ p ∈ S, X m t p := by
  obtain ⟨S,hs⟩ := unbounded_primes m B
  have hc : Continuous (fun t => ∑ p ∈ S, X m t p) := by
    apply continuous_finset_sum
    intro p _
    exact (Real.continuous_const_rpow (Nat.cast_ne_zero.mpr p.property.1.ne_zero)).comp
      continuous_id.neg
  have h : ∀ᶠ t in 𝓝[>] (1:ℝ), B < ∑ p ∈ S, X m t p :=
    (hc.continuousAt.eventually (lt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,lt⟩ := (h.and (show ∀ᶠ t in 𝓝[>] (1:ℝ), t ∈ Ioo 1 2 from
    Ioo_mem_nhdsGT (by norm_num))).exists
  exact ⟨t,lt.1,lt.2,S,ht⟩

lemma euler_lower (hm : m.Prime) (ht : 1 < t) (S : Finset (Qp m)) (j : ℕ) :
    (∑ p ∈ S, X m t p) * P m t j ≤ ((j+1:ℕ):ℝ) * P m t (j+1) := by
  have h (p : Qp m) (i : ℕ) : P m t i ≤ geo (X m t p) (P m t) i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [geo]
      exact le_add_of_nonneg_right (mul_nonneg (prime_pow_unit ht p.property.1).1.le
        ((P_pos ht i).le.trans ih))
  have e := (pure_euler hm ht).euler (j+1)
  rw [Finset.sum_mul, ← e.tsum_eq]
  refine (Finset.sum_le_sum (s := S) (fun p _ =>
    mul_le_mul_of_nonneg_left (h p j) (show 0 ≤ X m t p from
      (prime_pow_unit ht p.property.1).1.le))).trans ?_
  exact e.summable.sum_le_tsum S (fun p _ => mul_nonneg (prime_pow_unit ht p.property.1).1.le
    ((P_pos ht j).le.trans (h p j)))

lemma early_positive (hm : m.Prime) (j : ℕ) (hg : 0 < g) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧ 0 < diffAt (P m) g j t := by
  obtain ⟨t,ht,ht',S,hS⟩ := near_one m (g+j : ℕ)
  refine ⟨t,ht,ht',?_⟩
  rw [diffAt,gap_add,sub_pos]
  have step (i : ℕ) (hl : i < g+j) : P m t i < P m t (i+1) := by
    have hc : ((i+1:ℕ):ℝ) ≤ ((g+j:ℕ):ℝ) := by exact_mod_cast hl
    exact lt_of_mul_lt_mul_left
      ((mul_lt_mul_of_pos_right (hc.trans_lt hS) (P_pos ht i)).trans_le (euler_lower hm ht S i))
      (by positivity)
  have h (i : ℕ) (h1 : j < i) (h2 : i ≤ g+j) : P m t j < P m t i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : i = j
      · subst i; exact step _ (by omega)
      exact (ih (by omega) (by omega)).trans (step _ (by omega))
  exact h _ (by omega) le_rfl

end Whole
end ModuleRootsLower

/-! ## RootsUpper -/
section ModuleRootsUpper
/-! A telescoping majorant at t ≥ 2. Combined with decreasing adjacent
ratios this gives the right-hand sign for every rank comparison. -/
namespace Whole
open Transport

private def recipPrev (n : ℕ) : ℝ := 1 / max 1 ((n:ℝ)-1)

private lemma raw_first (m n : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    raw m 1 n t ≤ recipPrev n - recipPrev (n+1) := by
  by_cases hn : n ∈ rough m 1
  · have hn' : n ≠ 1 := by
      intro h
      have hr := hn.1.2
      simp [h,rank] at hr
    have h2 : (2:ℝ) ≤ n := by
      have := hn.1.1
      exact_mod_cast (show 2 ≤ n by omega)
    have hp : 0 < (n:ℝ) := by linarith
    have hq : 0 < (n:ℝ)-1 := by linarith
    rw [raw,Set.indicator_of_mem hn]
    calc
      _ ≤ (n:ℝ)^(-(2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := by
        unfold recipPrev
        rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
          max_eq_right (by linarith : 1 ≤ (n:ℝ)-1),max_eq_right (by linarith : 1 ≤ (n:ℝ)),
          Real.rpow_neg hp.le,Real.rpow_two]
        field_simp
        nlinarith
  rw [raw,Set.indicator_of_notMem hn,sub_nonneg]
  apply one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  apply max_le_max le_rfl
  exact sub_le_sub_right (by exact_mod_cast Nat.le_succ n) _

theorem P_first_le_one (m : ℕ) {t : ℝ} (ht : 2 ≤ t) : P m t 1 ≤ 1 := by
  have h := (raw_sum m 1 (show 1 < t by linarith)).tendsto_sum_nat
  apply le_of_tendsto h
  refine Filter.Eventually.of_forall (fun N => ?_)
  refine (Finset.sum_le_sum (s := Finset.range N) (fun n _ => raw_first m n ht)).trans ?_
  have he := Finset.sum_range_sub (fun i => -recipPrev i) N
  simp only [sub_neg_eq_add, neg_add_eq_sub] at he
  rw [he]
  have hn : 0 ≤ recipPrev N := by
    unfold recipPrev
    exact div_nonneg zero_le_one (le_trans zero_le_one (le_max_left ..))
  have h0 : recipPrev 0 = 1 := by norm_num [recipPrev]
  linarith

theorem late_nonpos {m : ℕ} (hm : m.Prime) (j g : ℕ) :
    Transport.diffAt (P m) g j 2 ≤ 0 := by
  have ht : (1:ℝ) < 2 := by norm_num
  have h : Antitone (P m 2) := by
    apply antitone_nat_of_succ_le
    intro i
    have hle := (pure_strict hm ht).antitone (Nat.zero_le i)
    simp only [P_zero,div_one] at hle
    exact (div_le_one (P_pos ht _)).mp (hle.trans (P_first_le_one m le_rfl))
  rw [diffAt,gap_add,sub_nonpos]
  exact h (by omega)

end Whole
end ModuleRootsUpper

/-! ## RoughOnePrime -/
section ModuleRoughOnePrime
/-! Dyadic prime estimate for any positive power of the logarithm.
This extends the dyadic estimate in Farhi/Prime.lean from power 1 to d > 0. -/

open Finset
namespace Whole.RoughOne

def cost (d : ℝ) (n : ℕ) := 1 / ((n:ℝ) * (Real.log n)^d)

lemma cost_nonneg (d : ℝ) (n : ℕ) : 0 ≤ cost d n :=
  div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Real.log_natCast_nonneg n) _))

private theorem log_primes_le (s : Finset ℕ) (N : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ N) :
    (∑ p ∈ s, Real.log (p : ℝ)) ≤ N * Real.log 4 := by
  calc
    _ ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hP, hN⟩ := hs p hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hN), hP⟩
      · exact fun p _ _ => Real.log_natCast_nonneg p
    _ = Real.log (primorial N : ℝ) := by
      rw [primorial, Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (mem_filter.mp hp).2.pos.ne'
    _ ≤ Real.log ((4 : ℝ) ^ N) := by
      apply Real.log_le_log
      · exact_mod_cast primorial_pos N
      · exact_mod_cast primorial_le_four_pow N
    _ = _ := Real.log_pow 4 N

private def majorant (d : ℝ) (k : ℕ) :=
  (2 * Real.log 4 / (Real.log 2)^(d+1)) * (1 / (k : ℝ)^(d+1))

private theorem majorant_summable {d : ℝ} (hd : 0 < d) : Summable (majorant d) :=
  (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < d+1)).mul_left
    (2 * Real.log 4 / (Real.log 2)^(d+1))

private theorem majorant_nonneg (d : ℝ) (k : ℕ) : 0 ≤ majorant d k := by
  have : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold majorant
  positivity

private theorem block_le {d : ℝ} (hd : 0 < d) (s : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p = k) :
    (∑ p ∈ s, cost d p) ≤ majorant d k := by
  let D := (2 : ℝ)^k * (k * Real.log 2)^(d+1)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  calc
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) / D := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hP, hK⟩ := hs p hp
      have hpos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hP.one_lt)
      have hpk : (2 : ℝ)^k ≤ p := by
        rw [← hK]
        exact_mod_cast Nat.pow_log_le_self 2 hP.ne_zero
      have hl : k * Real.log 2 ≤ Real.log p := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpk
      calc
        _ = Real.log (p : ℝ) / (p * (Real.log p)^(d+1)) := by
          rw [Real.rpow_add hpos, Real.rpow_one, ← mul_assoc]
          exact (mul_div_mul_right 1 ((p:ℝ) * (Real.log p)^d) hpos.ne').symm.trans
            (by rw [one_mul])
        _ ≤ _ := by unfold D; gcongr
    _ = (∑ p ∈ s, Real.log (p : ℝ)) / D := by simp only [div_eq_mul_inv, sum_mul]
    _ ≤ ((↑(2 ^ (k+1) : ℕ) : ℝ) * Real.log 4) / D := by
      refine div_le_div_of_nonneg_right (log_primes_le s _ ?_) hD.le
      intro p hp
      obtain ⟨hP, hK⟩ := hs p hp
      rw [← hK]
      exact ⟨hP, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le⟩
    _ = majorant d k := by
      unfold majorant D
      push_cast
      rw [pow_succ,Real.mul_rpow (Nat.cast_nonneg _) htwo.le]
      field_simp

private theorem finite_primes_le {d : ℝ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, cost d p) ≤ ∑' k, majorant d k := by
  let t := s.image (Nat.log 2)
  have hmem : ∀ p ∈ s, Nat.log 2 p ∈ t := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hmem (cost d)]
  refine le_trans (sum_le_sum ?_) ((majorant_summable hd).sum_le_tsum t fun k _ => majorant_nonneg d k)
  intro k hk
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  have hpos : 0 < Nat.log 2 p := by
    have h := Nat.log_mono_right (b := 2) (hs p hp).two_le
    exact lt_of_lt_of_le (by decide : 0 < Nat.log 2 2) h
  apply block_le hd _ _ hpos
  intro q hq
  obtain ⟨hqs, hqk⟩ := mem_filter.mp hq
  exact ⟨hs q hqs, hqk⟩

theorem prime_summable {d : ℝ} (hd : 0 < d) :
    Summable ({p : ℕ | p.Prime}.indicator (cost d)) := by
  refine summable_of_sum_le (c := ∑' k, majorant d k)
    (Set.indicator_nonneg (fun n _ => cost_nonneg d n)) ?_
  intro s
  calc
    _ = ∑ p ∈ s.filter Nat.Prime, cost d p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [hp]
    _ ≤ _ := finite_primes_le hd _ (fun p hp => (mem_filter.mp hp).2)

end Whole.RoughOne
end ModuleRoughOnePrime

/-! ## RoughOne -/
section ModuleRoughOne
/-! Summability at s = 1 for each fixed layer. Splitting n = p q gives
(log n)^d ≥ (log p)^(d/2) (log q)^(d/2). No uniformity in the layer
index is needed. -/
namespace Whole
namespace RoughOne

private lemma cost_prod {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {d : ℝ} (hd : 0 < d) : cost d (p*q) ≤ cost (d/2) p * cost (d/2) q := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hq0 : (0:ℝ) < q := zero_lt_one.trans hq'
  have hlp := Real.log_pos hp'
  have hlq := Real.log_pos hq'
  have half : 0 < d/2 := by linarith
  have hL : (Real.log p)^(d/2) * (Real.log q)^(d/2) ≤
      (Real.log p + Real.log q)^d := by
    calc
      _ ≤ (Real.log p + Real.log q)^(d/2) * (Real.log p + Real.log q)^(d/2) :=
        mul_le_mul (Real.rpow_le_rpow hlp.le (by linarith) half.le)
          (Real.rpow_le_rpow hlq.le (by linarith) half.le)
          (Real.rpow_nonneg hlq.le _) (Real.rpow_nonneg (by linarith) _)
      _ = _ := by rw [← Real.rpow_add (by linarith : 0 < Real.log p + Real.log q),add_halves]
  unfold cost
  rw [Nat.cast_mul, Real.log_mul hp0.ne' hq0.ne',div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_mul_mul_comm (p:ℝ)]
  exact mul_le_mul_of_nonneg_left hL (by positivity)

private def splitN (n : ℕ) := (n.minFac, n / n.minFac)

private lemma split_injective : Function.Injective splitN := by
  intro a b h
  have he := congrArg (fun x : ℕ × ℕ => x.1 * x.2) h
  simpa only [splitN, Nat.mul_div_cancel' (Nat.minFac_dvd _)] using he

private lemma layer_gt_one {n j : ℕ} (hn : n ∈ layer (j+1)) : 1 < n := by
  have hne : n ≠ 1 := by
    intro e
    have h := hn.2
    simp [e,rank] at h
  have := hn.1
  omega

private lemma layer_summable (j : ℕ) {d : ℝ} (hd : 0 < d) :
    Summable ((layer (j+1)).indicator (cost d)) := by
  induction j generalizing d with
  | zero =>
    refine Summable.of_nonneg_of_le (Set.indicator_nonneg (fun n _ => cost_nonneg d n)) ?_
      (prime_summable hd)
    intro n
    by_cases hn : n ∈ layer (0+1)
    · have hp : n.Prime := by
        obtain ⟨p,a,hp,ha,h⟩ := Last.split_rank hn
        rwa [ha,Last.one_of_rank h,mul_one]
      rw [Set.indicator_of_mem hn,Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp)]
    rw [Set.indicator_of_notMem hn]
    exact Set.indicator_nonneg (fun _ _ => cost_nonneg _ _) _
  | succ j ih =>
    have half : 0 < d/2 := by linarith
    have h1 : 0 ≤ ({p : ℕ | p.Prime}.indicator (cost (d/2))) :=
      Set.indicator_nonneg (fun _ _ => cost_nonneg _ _)
    have h2 : 0 ≤ ((layer (j+1)).indicator (cost (d/2))) :=
      Set.indicator_nonneg (fun _ _ => cost_nonneg _ _)
    have hs := ((prime_summable half).mul_of_nonneg (ih half) h1 h2).comp_injective split_injective
    refine Summable.of_nonneg_of_le (Set.indicator_nonneg (fun n _ => cost_nonneg d n)) ?_ hs
    intro n
    simp only [Function.comp_apply, splitN]
    by_cases hn : n ∈ layer (j+1+1)
    · have hp := Nat.minFac_prime (layer_gt_one hn).ne'
      have eq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hq : n / n.minFac ∈ layer (j+1) := by
        have h0 : n.minFac * (n / n.minFac) ≠ 0 := by rw [eq]; exact hn.1
        have hr : rank (n.minFac * (n / n.minFac)) = j+1+1 := by rw [eq]; exact hn.2
        rw [Last.rank_prime hp (right_ne_zero_of_mul h0)] at hr
        exact ⟨right_ne_zero_of_mul h0, by omega⟩
      rw [Set.indicator_of_mem hn,
        Set.indicator_of_mem (show n.minFac ∈ {p : ℕ | p.Prime} from hp), Set.indicator_of_mem hq]
      have h := cost_prod hp.one_lt (layer_gt_one hq) hd
      rwa [eq] at h
    rw [Set.indicator_of_notMem hn]
    exact mul_nonneg (h1 _) (h2 _)

theorem rough_cost (m j : ℕ) {d : ℝ} (hd : 0 < d) :
    Summable ((rough m j).indicator (cost d)) := by
  cases j with
  | zero =>
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    exact Set.indicator_of_notMem (fun h => hn (Finset.mem_singleton.mpr (Last.one_of_rank h.1))) _
  | succ j =>
    refine Summable.of_nonneg_of_le (Set.indicator_nonneg (fun n _ => cost_nonneg d n)) ?_
      (layer_summable j hd)
    intro n
    by_cases hn : n ∈ rough m (j+1)
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn.1]
    rw [Set.indicator_of_notMem hn]
    exact Set.indicator_nonneg (fun _ _ => cost_nonneg _ _) _

end RoughOne

theorem rough_summable_one (m j : ℕ) : Summable ((rough m j).indicator (wt 1 0)) := by
  have he : wt 1 0 = RoughOne.cost 1 := by
    funext n
    simp [wt,RoughOne.cost,Real.rpow_neg_one,div_eq_mul_inv,mul_comm]
  rw [he]
  exact RoughOne.rough_cost m j zero_lt_one

end Whole
end ModuleRoughOne

/-! ## TransportMoment -/
section ModuleTransportMoment
/-! A signed kernel of mass zero with one transition from negative to
positive has a strictly positive first moment. -/

open Set MeasureTheory
namespace Whole.Transport

abbrev ray := volume.restrict (Ioi (0:ℝ))

lemma pos_ray {f : ℝ → ℝ} (hf : Integrable f ray) {a : ℝ} (ha : 0 < a)
    (hn : ∀ u, 0 < u → 0 ≤ f u) (hp : ∀ u, 0 < u → u < a → 0 < f u) :
    0 < ∫ u, f u ∂ray := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hn) hf).mpr
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have hsub : Ioo 0 a ⊆ Function.support f ∩ Ioi 0 := by
    intro u hu
    exact ⟨(hp u hu.1 hu.2).ne',hu.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr ha

lemma first_moment {f : ℝ → ℝ} (hf : Integrable f ray)
    (hm : Integrable (fun u => u * f u) ray)
    (h0 : (∫ u, f u ∂ray) = 0)
    {a : ℝ} (ha : 0 < a)
    (hn : ∀ u, 0 < u → u < a → f u < 0)
    (ht : ∀ u v, 0 < u → u < v → 0 < f u → 0 ≤ f v) :
    0 < ∫ u, u * f u ∂ray := by
  let S := {u | 0 < u ∧ 0 < f u}
  have hs : S.Nonempty := by
    by_contra h
    have h' : ∀ u, 0 < u → 0 ≤ -f u := by
      intro u hu
      exact neg_nonneg.mpr (le_of_not_gt (fun hfu => h ⟨u,hu,hfu⟩))
    have bad := pos_ray (f := fun u => -f u) hf.neg ha h'
      (fun u hu hua => neg_pos.mpr (hn u hu hua))
    rw [integral_neg, h0, neg_zero] at bad
    exact lt_irrefl _ bad
  have hlow : ∀ u ∈ S, a ≤ u := by
    intro u hu
    exact le_of_not_gt (fun hua => hu.2.not_ge (hn u hu.1 hua).le)
  let c := sInf S
  have hac : a ≤ c := le_csInf hs hlow
  have hcenter : 0 < ∫ u, u * f u - c * f u ∂ray := by
    refine pos_ray (hm.sub (hf.const_mul c)) ha ?_ ?_
    · intro u hu
      rw [← sub_mul]
      rcases lt_trichotomy u c with h|h|h
      · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) ?_
        exact le_of_not_gt (fun hh => h.not_ge (csInf_le (s := S) ⟨a,hlow⟩ ⟨hu,hh⟩))
      · rw [h, sub_self, zero_mul]
      · obtain ⟨v,hv,hvu⟩ := exists_lt_of_csInf_lt hs h
        exact mul_nonneg (sub_nonneg.mpr h.le) (ht v u hv.1 hvu hv.2)
    · intro u hu hua
      rw [← sub_mul]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hua.trans_le hac)) (hn u hu hua)
  rw [integral_sub hm (hf.const_mul c), integral_const_mul, h0, mul_zero, sub_zero] at hcenter
  exact hcenter

end Whole.Transport
end ModuleTransportMoment

/-! ## TransportSign -/
section ModuleTransportSign
/-! Lemma 4, sign and moment arguments on the half-line. -/

open Set MeasureTheory
namespace Whole.Transport

def lap (f : ℝ → ℝ) (s h : ℝ) := ∫ u, kernel f s h u ∂ray
def slopeH (f : ℝ → ℝ) (s h : ℝ) := -(∫ u, u * kernel f s h u ∂ray)

/-- Analytic regularity needed for the shift h+r. The last identity is the
directional derivative at a zero, from the shifted integral formula. -/
structure Regular (f : ℝ → ℝ) (r : ℝ) : Prop where
  ki : ∀ s, 1 ≤ s → ∀ h, 0 ≤ h → Integrable (kernel f s (h+r)) ray
  mi : ∀ s, 1 < s → ∀ h, 0 < h → Integrable (fun u => u * kernel f s (h+r) u) ray
  cont : ContinuousOn (fun p : ℝ × ℝ => lap f p.1 (p.2+r)) (Ici 1 ×ˢ Ici 0)
  line : ∀ s, 1 < s → ∀ h, 0 < h → lap f s (h+r) = 0 →
    ∀ v : ℝ, HasDerivAt (fun t => lap f t (h + v*(t-s) + r))
      (-f s + v*slopeH f s (h+r)) s

variable {f l : ℝ → ℝ} {s h r a z b : ℝ}

lemma Drops.negative_after (hD : Drops f a) (hs : a ≤ s)
    (hi : Integrable (kernel f s h) ray) : lap f s h < 0 := by
  have hn : ∀ u : ℝ, 0 < u → 0 < -kernel f s h u := by
    intro u hu
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) (hD.neg _ (by linarith)))
  have hp := pos_ray (f := fun u => -kernel f s h u) hi.neg zero_lt_one
    (fun u hu => (hn u hu).le) (fun u hu _ => hn u hu)
  rw [integral_neg] at hp
  exact neg_pos.mp hp

lemma Drops.increase {k : ℝ} (hd : Drops f a) (hs : 1 ≤ s) (hsa : s < a)
    (hhk : h < k) (hi : Integrable (kernel f s h) ray)
    (ki : Integrable (kernel f s k) ray) (hpos : 0 ≤ lap f s h) :
    0 < lap f s k := by
  let c := Real.exp ((h-k)*(a-s))
  let P := fun u => kernel f s k u - c * kernel f s h u
  have he : ∀ u, P u =
      (Real.exp (-k*u) - Real.exp ((h-k)*(a-s) + -h*u)) * f (s+u) := by
    intro u
    unfold P kernel c
    rw [Real.exp_add]
    ring
  have hp : ∀ u, 0 < u → u < a-s → 0 < P u := by
    intro u hu hua
    rw [he]
    apply mul_pos _ (hd.pos _ (by linarith) (by linarith))
    rw [sub_pos, Real.exp_lt_exp]
    linarith [mul_pos (sub_pos.mpr hhk) (sub_pos.mpr hua)]
  have hn : ∀ u, 0 < u → 0 ≤ P u := by
    intro u hu
    rcases lt_trichotomy u (a-s) with hlt|heq|hgt
    · exact (hp _ hu hlt).le
    · rw [he, show s+u=a by linarith, hd.root, mul_zero]
    · rw [he]
      apply mul_nonneg_of_nonpos_of_nonpos _ (hd.neg _ (by linarith)).le
      rw [sub_nonpos, Real.exp_le_exp]
      linarith [mul_pos (sub_pos.mpr hhk) (sub_pos.mpr hgt)]
  have hh := pos_ray (f := P) (ki.sub (hi.const_mul c)) (sub_pos.mpr hsa) hn hp
  unfold P at hh
  rw [integral_sub ki (hi.const_mul c), integral_const_mul] at hh
  exact (mul_nonneg (Real.exp_pos _).le hpos).trans_lt (sub_pos.mp hh)

lemma Drops.slope_pos (hd : Drops f a) (hs : 1 < s) (hsa : s < a)
    (hi : Integrable (kernel f s h) ray)
    (hm : Integrable (fun u => u * kernel f s h u) ray)
    (h0 : lap f s h = 0) : 0 < slopeH f s h := by
  have hh : 0 < ∫ u, u * (-kernel f s h u) ∂ray := by
    refine first_moment (f := fun u => -kernel f s h u) hi.neg ?_ ?_ (sub_pos.mpr hsa) ?_ ?_
    · simp only [mul_neg]
      exact hm.neg
    · unfold lap at h0
      rw [integral_neg, h0, neg_zero]
    · intro u hu hua
      exact neg_lt_zero.mpr
        (mul_pos (Real.exp_pos _) (hd.pos _ (by linarith) (by linarith)))
    · intro u v _ huv hp
      have ha : a < s+u := by
        by_contra! hle
        have hnn : 0 ≤ f (s+u) := by
          rcases hle.eq_or_lt with he|hlt
          · rw [he, hd.root]
          · exact (hd.pos _ (by linarith) hlt).le
        exact (neg_pos.mp hp).not_ge (mul_nonneg (Real.exp_pos _).le hnn)
      exact neg_nonneg.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (hd.neg _ (by linarith))).le
  simp only [mul_neg, integral_neg] at hh
  exact hh

theorem OrderedDrops.slope_compare (hd : OrderedDrops f l a z b)
    (hs : 1 < s) (hsa : s < a)
    (hi : Integrable (kernel f s h) ray) (ki : Integrable (kernel l s (h+b)) ray)
    (hm : Integrable (fun u => u * kernel f s h u) ray)
    (km : Integrable (fun u => u * kernel l s (h+b) u) ray)
    (h0 : lap f s h = 0) (k0 : lap l s (h+b) = 0) :
    slopeH f s h < (f s / l s) * slopeH l s (h+b) := by
  let c := f s / l s
  have he : (fun u => u * contrast f l s h b u) =
      (fun u => u * kernel f s h u - c * (u * kernel l s (h+b) u)) := by
    funext u
    unfold contrast c
    ring
  have hp : 0 < ∫ u, u * contrast f l s h b u ∂ray := by
    refine first_moment (f := contrast f l s h b) (hi.sub (ki.const_mul c)) ?_ ?_
      (sub_pos.mpr hsa) ?_ ?_
    · rw [he]
      exact hm.sub (km.const_mul c)
    · unfold lap at h0 k0
      unfold contrast
      rw [integral_sub hi (ki.const_mul c), integral_const_mul, h0, k0, mul_zero, sub_zero]
    · intro u hu hua
      exact hd.contrast_neg hs hsa h hu (by linarith [hd.earlier])
    · exact fun u v hu huv ht => (hd.contrast_rise hs hsa h hu huv ht).le
  rw [he, integral_sub hm (km.const_mul c), integral_const_mul] at hp
  unfold slopeH
  rw [mul_neg, neg_lt_neg_iff]
  exact sub_pos.mp hp

end Whole.Transport
end ModuleTransportSign

/-! ## TransportBridge -/
section ModuleTransportBridge
open Set MeasureTheory
namespace Whole.Transport

/-- The paper's unsigned coefficients a_j(t), for the actual rough layers. -/
lemma P_subtype (m : ℕ) (t : ℝ) (j : ℕ) :
    P m t j = ∑' n : rough m j, (n.val : ℝ) ^ (-t) := by
  unfold P mass
  rw [← tsum_subtype]

def Converges (m j : ℕ) (s h : ℝ) :=
  Summable (fun n : rough m j => wt s h n.val)

variable {m j : ℕ} {s h : ℝ}

lemma rough_denom (n : rough m j) (hh : 0 ≤ h) (hpos : 0 < h ∨ 0 < j) :
    0 < h + Real.log n.val := by
  have h1 : 1 ≤ (n.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
  rcases hpos with hh'|hj
  · exact add_pos_of_pos_of_nonneg hh' (Real.log_nonneg h1)
  have hn : 1 < n.val := by
    have hne : n.val ≠ 1 := by
      intro he
      have hr := n.property.1.2
      rw [he] at hr
      simp [rank] at hr
      omega
    have := n.property.1.1
    omega
  exact add_pos_of_nonneg_of_pos hh (Real.log_pos (by exact_mod_cast hn))

lemma rough_kernel_lap (hh : 0 ≤ h) (hpos : 0 < h ∨ 0 < j)
    (hc : Converges m j s h) :
    lap (fun t => P m t j) s h = U m j s h := by
  let B := fun (n : rough m j) (u : ℝ) =>
    (n.val:ℝ) ^ (-s) * Real.exp (-(h + Real.log n.val) * u)
  have hi (n : rough m j) : Integrable (B n) ray :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (rough_denom n hh hpos)) 0).const_mul _
  have he (n : rough m j) : (∫ u, B n u ∂ray) = wt s h n.val := by
    unfold B ray wt
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (rough_denom n hh hpos))]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]
  have hn (n : rough m j) (u : ℝ) : 0 ≤ B n u :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  have hs : Summable (fun n => ∫ u, ‖B n u‖ ∂ray) := by
    simpa only [Real.norm_of_nonneg (hn _ _), he] using hc
  have hB : kernel (fun t => P m t j) s h = (fun u => ∑' n, B n u) := by
    funext u
    simp only [kernel, P_subtype, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hp : 0 < (n.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
    unfold B
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold lap U mass
  rw [hB, ← integral_tsum_of_summable_integral_norm hi hs, ← tsum_subtype]
  exact tsum_congr he

lemma rough_kernel_int (hm : m.Prime) (hh : 0 ≤ h) (hpos : 0 < h ∨ 0 < j)
    (hc : Converges m j s h) :
    Integrable (kernel (fun t => P m t j) s h) ray := by
  have hmem : m^j ∈ rough m j := by
    refine ⟨⟨pow_ne_zero j hm.ne_zero, by simp [rank,hm.primeFactorsList_pow]⟩,?_⟩
    intro p hp hd
    exact ((Nat.prime_dvd_prime_iff_eq hp hm).mp (hp.dvd_of_dvd_pow hd)).symm.le
  have hp (n : rough m j) : 0 < wt s h n.val :=
    div_pos (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1) _)
      (rough_denom n hh hpos)
  have hu : 0 < U m j s h := by
    unfold U mass
    rw [← tsum_subtype]
    exact hc.tsum_pos (fun n => (hp n).le) ⟨_,hmem⟩ (hp _)
  rw [← rough_kernel_lap hh hpos hc] at hu
  by_contra hni
  exact hu.ne' (integral_undef hni)

lemma rough_lap_diff {g : ℕ} (hm : m.Prime) (hh : 0 ≤ h) (hpos : 0 < h ∨ 0 < j)
    (hc : Converges m (g+j) s h) (hc' : Converges m j s h) :
    lap (diffAt (P m) g j) s h = U m (g+j) s h - U m j s h := by
  have hpos' : 0 < h ∨ 0 < g+j := hpos.imp_right (by omega)
  have hi := rough_kernel_int hm hh hpos' hc
  have hi' := rough_kernel_int hm hh hpos hc'
  rw [← rough_kernel_lap hh hpos' hc, ← rough_kernel_lap hh hpos hc']
  unfold lap
  rw [← integral_sub hi hi']
  simp only [kernel, diffAt, gap_add, mul_sub]

end Whole.Transport
end ModuleTransportBridge

/-! ## TransportLayer -/
section ModuleTransportLayer
open Set MeasureTheory
namespace Whole.Transport

def BaseSum (m : ℕ) : Prop := ∀ j : ℕ, 0 < j → Converges m j 1 0

variable {m j : ℕ} {s h r : ℝ}

lemma wt_decrease (n : rough m j) (hs : 1 ≤ s) (hr : 0 ≤ r) (hh : r ≤ h)
    (hp : 0 < r ∨ 0 < j) : wt s h n.val ≤ wt 1 r n.val := by
  have hn : 1 ≤ (n.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
  apply div_le_div₀
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hs)
  · exact rough_denom n hr hp
  · exact add_le_add_left hh _

lemma BaseSum.converges (hb : BaseSum m) (j : ℕ) (hs : 1 ≤ s) (hh : 0 ≤ h) :
    Converges m j s h := by
  by_cases hj : j = 0
  · subst j
    have h1 : 1 ∈ rough m 0 := by
      refine ⟨⟨one_ne_zero, by simp [rank]⟩,fun p hp hd => ?_⟩
      exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
    apply summable_of_ne_finset_zero (s := {⟨1,h1⟩})
    intro n hn
    exact (hn (Finset.mem_singleton.mpr (Subtype.ext (Last.one_of_rank n.property.1)))).elim
  have hp := Nat.pos_of_ne_zero hj
  exact Summable.of_nonneg_of_le (fun n => wt_nonneg s hh n.val)
    (fun n => wt_decrease n hs le_rfl hh (Or.inr hp)) (hb _ hp)

lemma BaseSum.U_cont (hb : BaseSum m) (hr : 0 ≤ r) (hp : 0 < r ∨ 0 < j) :
    ContinuousOn (fun p : ℝ × ℝ => U m j p.1 (p.2+r)) (Ici 1 ×ˢ Ici 0) := by
  have hU (t y : ℝ) : U m j t y = ∑' n : rough m j, wt t y n.val := by
    unfold U mass
    rw [← tsum_subtype]
  simp only [hU]
  refine continuousOn_tsum (f := fun (n : rough m j) (p : ℝ × ℝ) => wt p.1 (p.2+r) n.val)
    ?_ (hb.converges j le_rfl hr) ?_
  · intro n p h
    have hden : 0 < p.2+r+Real.log n.val := by
      have hp' : 0 ≤ p.2 := h.2
      linarith [rough_denom n hr hp]
    have hpos : 0 < (n.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
    simp only [wt, Real.rpow_def_of_pos hpos]
    fun_prop (disch := exact hden.ne')
  · intro n p h
    have hp' : 0 ≤ p.2 := h.2
    rw [Real.norm_of_nonneg (wt_nonneg _ (add_nonneg hp' hr) _)]
    exact wt_decrease n h.1 hr (by linarith) hp

lemma BaseSum.lap_diff (hb : BaseSum m) (hm : m.Prime) (g : ℕ) (hs : 1 ≤ s)
    (hh : 0 ≤ h) (hp : 0 < h ∨ 0 < j) :
    lap (diffAt (P m) g j) s h = U m (g+j) s h - U m j s h :=
  rough_lap_diff hm hh hp (hb.converges _ hs hh) (hb.converges _ hs hh)

lemma BaseSum.integrable_diff (hb : BaseSum m) (hm : m.Prime) (g : ℕ) (hs : 1 ≤ s)
    (hh : 0 ≤ h) (hp : 0 < h ∨ 0 < j) :
    Integrable (kernel (diffAt (P m) g j) s h) ray := by
  have hp' : 0 < h ∨ 0 < g+j := hp.imp_right (by omega)
  have h₁ := rough_kernel_int hm hh hp' (hb.converges _ hs hh)
  have h₂ := rough_kernel_int hm hh hp (hb.converges _ hs hh)
  unfold kernel
  simpa only [kernel,diffAt,gap_add,mul_sub,Pi.sub_def] using h₁.sub h₂

lemma BaseSum.cont_diff (hb : BaseSum m) (hm : m.Prime) (g : ℕ)
    (hr : 0 ≤ r) (hp : 0 < r ∨ 0 < j) :
    ContinuousOn (fun p : ℝ × ℝ => lap (diffAt (P m) g j) p.1 (p.2+r)) (Ici 1 ×ˢ Ici 0) := by
  have hp' : 0 < r ∨ 0 < g+j := hp.imp_right (by omega)
  refine ((hb.U_cont hr hp').sub (hb.U_cont hr hp)).congr ?_
  intro p h
  have hp0 : 0 ≤ p.2 := h.2
  exact hb.lap_diff hm _ h.1 (add_nonneg hp0 hr) (hp.imp_left (by intro hr';linarith))

end Whole.Transport
end ModuleTransportLayer

/-! ## TransportLapMoment -/
section ModuleTransportLapMoment
open Set MeasureTheory
namespace Whole.Transport

def squaredWeight (s h : ℝ) (n : ℕ) := wt s h n / (h+Real.log n)
def moment (m j : ℕ) (s h : ℝ) := ∑' n : rough m j, squaredWeight s h n.val

variable {m j : ℕ} {s h : ℝ}

lemma squared_summable (hh : 0 < h) (hc : Converges m j s h) :
    Summable (fun n : rough m j => squaredWeight s h n.val) := by
  unfold Converges at hc
  apply Summable.of_nonneg_of_le _ _ (hc.div_const h)
  · intro n
    exact div_nonneg (wt_nonneg s hh.le _) (rough_denom n hh.le (Or.inl hh)).le
  · intro n
    exact div_le_div_of_nonneg_left (wt_nonneg s hh.le _) hh
      (le_add_of_nonneg_right (Real.log_natCast_nonneg _))

lemma exp_moment {d : ℝ} (hd : 0 < d) :
    (∫ u, u * Real.exp (-d * u) ∂ray) = (1/d)^2 := by
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 2 by norm_num) hd
  have hg : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  simpa only [show (2:ℝ)-1=1 by norm_num, Real.rpow_one, Real.rpow_two,
    neg_mul, hg, mul_one, ray] using H

lemma rough_kernel_moment (hh : 0 < h) (hc : Converges m j s h) :
    (∫ u, u * kernel (fun t => P m t j) s h u ∂ray) = moment m j s h := by
  let B := fun (n : rough m j) (u : ℝ) =>
    (n.val:ℝ) ^ (-s) * (u * Real.exp (-(h + Real.log n.val) * u))
  have he (n : rough m j) : (∫ u, B n u ∂ray) = squaredWeight s h n.val := by
    unfold B squaredWeight wt
    rw [integral_const_mul, exp_moment (rough_denom n hh.le (Or.inl hh))]
    ring
  have hi (n : rough m j) : Integrable (B n) ray := by
    by_contra hni
    have hp := rough_denom n hh.le (Or.inl hh)
    have hp' : 0 < (n.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
    have hpos : 0 < squaredWeight s h n.val :=
      div_pos (div_pos (Real.rpow_pos_of_pos hp' _) hp) hp
    exact hpos.ne' ((he n).symm.trans (integral_undef hni))
  have hs : Summable (fun n => ∫ u, ‖B n u‖ ∂ray) := by
    apply (squared_summable hh hc).congr
    intro n
    rw [← he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (le_of_lt hu) (Real.exp_pos _).le))).symm
  have hB : (fun u => u * kernel (fun t => P m t j) s h u) = (fun u => ∑' n, B n u) := by
    funext u
    simp only [kernel, P_subtype, ← tsum_mul_left]
    apply tsum_congr
    intro n
    have hp : 0 < (n.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
    unfold B
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← Real.exp_add]
    rw [mul_left_comm (Real.exp _) u (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [hB, ← integral_tsum_of_summable_integral_norm hi hs]
  exact tsum_congr he

lemma rough_kernel_moment_int (hm : m.Prime) (hh : 0 < h) (hc : Converges m j s h) :
    Integrable (fun u => u * kernel (fun t => P m t j) s h u) ray := by
  have hp (n : rough m j) : 0 < squaredWeight s h n.val := by
    have hd := rough_denom n hh.le (Or.inl hh)
    exact div_pos (div_pos (Real.rpow_pos_of_pos
      (by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1) _) hd) hd
  have hu : 0 < moment m j s h :=
    (squared_summable hh hc).tsum_pos (fun n => (hp n).le) ⟨_,Last.rough_pow hm j⟩ (hp _)
  rw [← rough_kernel_moment hh hc] at hu
  by_contra hni
  exact hu.ne' (integral_undef hni)

end Whole.Transport
end ModuleTransportLapMoment

/-! ## TransportLine -/
section ModuleTransportLine
open Set Filter Topology
namespace Whole.Transport

def dirWt (v s h : ℝ) (n : ℕ) :=
  -Real.log n * wt s h n - v * squaredWeight s h n

variable {m j : ℕ} {s h t a c r v : ℝ}

lemma dirWt_eq (n : rough m j) (hh : 0 < h) :
    dirWt v s h n.val =
      (h * wt s h n.val - (n.val:ℝ)^(-s)) - v * squaredWeight s h n.val := by
  unfold dirWt
  congr 1
  unfold wt
  have hd := (rough_denom n hh.le (Or.inl hh)).ne'
  field_simp
  ring

lemma dirWt_deriv (n : rough m j) (hh : 0 < h+v*(t-s)+r) :
    HasDerivAt (fun y => wt y (h+v*(y-s)+r) n.val)
      (dirWt v t (h+v*(t-s)+r) n.val) t := by
  have hn : 0 < (n.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
  have hd := (rough_denom n hh.le (Or.inl hh)).ne'
  have h₁ : HasDerivAt (fun y => (n.val:ℝ)^(-y)) ((n.val:ℝ)^(-t) * (Real.log n.val * -1)) t := by
    simp only [Real.rpow_def_of_pos hn]
    exact ((hasDerivAt_id' t).neg.const_mul (Real.log n.val)).exp
  have h₂ : HasDerivAt (fun y => h+v*(y-s)+r+Real.log n.val) v t := by
    simpa only [mul_one] using (((((hasDerivAt_id' t).sub_const s).const_mul v).const_add h).add_const r).add_const
      (Real.log n.val)
  refine (h₁.div h₂ hd).congr_deriv ?_
  dsimp only [dirWt, squaredWeight, wt]
  field_simp

lemma dirWt_bound (n : rough m j) (ht : a < t) (hc : 0 < c) (hh : c < h) :
    ‖dirWt v t h n.val‖ ≤ (n.val:ℝ)^(-a) + ‖v‖ * ((n.val:ℝ)^(-a) / c / c) := by
  have hh' := hc.trans hh
  have h₁ := Real.log_natCast_nonneg n.val
  have hn : 1 ≤ (n.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg ht.le)
  have h₃ := wt_nonneg t hh'.le n.val
  have h₄ : c ≤ h + Real.log n.val := by linarith
  have h₅ : 0 ≤ squaredWeight t h n.val := div_nonneg h₃ (hc.le.trans h₄)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₃,
    Real.norm_of_nonneg h₅]
  apply add_le_add
  · have he : (h+Real.log n.val) * wt t h n.val = (n.val:ℝ)^(-t) :=
      mul_div_cancel₀ _ (hc.trans_le h₄).ne'
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hh'.le) h₃).trans (he.le.trans h₂)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine div_le_div₀ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le) ?_ hc h₄
    exact div_le_div₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h₂ hc h₄

lemma U_line (m j : ℕ) (hs : 1 < s) (hh : 0 < h) (hr : 0 ≤ r) (v : ℝ) :
    HasDerivAt (fun t => U m j t (h+v*(t-s)+r))
      (((h+r)*U m j s (h+r) - P m s j) - v*moment m j s (h+r)) s := by
  let a := (s+1)/2
  let c := h/2
  let Y := fun t => h+v*(t-s)+r
  have ha : 1 < a := by unfold a; linarith
  have has : a < s := by unfold a; linarith
  have hc : 0 < c := by unfold c; linarith
  have hY : ContinuousAt Y s := by unfold Y; fun_prop
  have hYs : Y s = h+r := by simp [Y]
  have hcs : c < Y s := by rw [hYs]; unfold c; linarith
  have hset : {t | a < t ∧ c < Y t} ∈ 𝓝 s :=
    inter_mem (lt_mem_nhds has) (hY.eventually (lt_mem_nhds hcs))
  obtain ⟨l,u,hs',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hset
  have summ (t : ℝ) (ht : 1 < t) :
      Summable (fun n : rough m j => (n.val:ℝ)^(-t)) :=
    (Real.summable_nat_rpow.mpr (show -t < -1 by linarith)).subtype _
  have hu := (summ a ha).add ((((summ a ha).div_const c).div_const c).mul_left ‖v‖)
  have hsum : Summable (fun n : rough m j => wt s (Y s) n.val) :=
    (wt_summable hs (hc.trans hcs).le).subtype _
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : rough m j) t => wt t (Y t) n.val)
    (g' := fun n t => dirWt v t (Y t) n.val) hu isOpen_Ioo isPreconnected_Ioo
    (fun n t ht => dirWt_deriv n (hc.trans (hsub ht).2))
    (fun n t ht => dirWt_bound n (hsub ht).1 hc (hsub ht).2)
    hs' hsum hs'
  have hd' : HasSum (fun n : rough m j => dirWt v s (Y s) n.val)
      (((h+r)*U m j s (h+r) - P m s j) - v*moment m j s (h+r)) := by
    rw [← hYs, P_subtype]
    unfold U mass
    rw [← tsum_subtype]
    exact (((hsum.hasSum.mul_left _).sub (summ s hs).hasSum).sub
      ((squared_summable (hc.trans hcs) hsum).hasSum.mul_left _)).congr_fun
        (fun n => dirWt_eq n (hc.trans hcs))
  have hU (t y : ℝ) : U m j t y = ∑' n : rough m j, wt t y n.val := by
    unfold U mass
    rw [← tsum_subtype]
  refine (show HasDerivAt (fun t => U m j t (h+v*(t-s)+r))
    (∑' n : rough m j, dirWt v s (Y s) n.val) s from ?_).congr_deriv hd'.tsum_eq
  simp only [hU]
  exact hd

end Whole.Transport
end ModuleTransportLine

/-! ## TransportZero -/
section ModuleTransportZero
open Set Filter Topology
namespace Whole.Transport

lemma left_of_positive_deriv {f : ℝ → ℝ} {s d : ℝ}
    (h : HasDerivAt f d s) (hd : 0 < d) (hf : f s = 0) :
    ∀ᶠ t in 𝓝[<] s, f t < 0 := by
  have hs := (h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually (lt_mem_nhds hd)
  filter_upwards [hs, self_mem_nhdsWithin] with t ht hts
  change 0 < slope f s t at ht
  rw [slope_def_field, hf, sub_zero] at ht
  exact (div_pos_iff.mp ht).resolve_left (fun e => (sub_neg.mpr hts).not_ge e.2.le) |>.1

lemma left_of_negative_deriv {f : ℝ → ℝ} {s d : ℝ}
    (h : HasDerivAt f d s) (hd : d < 0) (hf : f s = 0) :
    ∀ᶠ t in 𝓝[<] s, 0 < f t := by
  have hh := left_of_positive_deriv h.neg (neg_pos.mpr hd) (by simp [hf])
  simpa using hh

lemma stays_pos {G : ℝ → ℝ} {a s : ℝ} (hs : a ≤ s)
    (hc : ContinuousOn G (Icc a s)) (ha : 0 < G a)
    (hd : ∀ t, a < t → t ≤ s → G t = 0 → ∃ d, HasDerivAt G d t ∧ 0 < d) :
    0 < G s := by
  by_contra! h
  let T := Icc a s ∩ G ⁻¹' Iic 0
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u,hu⟩ := hT.exists_isLeast ⟨s,⟨hs,le_rfl⟩,h⟩
  obtain ⟨⟨hua,hus⟩,hu0⟩ := hu.1
  change G u ≤ 0 at hu0
  have hau : a < u := lt_of_le_of_ne hua (fun e => by subst u; exact ha.not_ge hu0)
  have hpos : ∀ t, a ≤ t → t < u → 0 < G t := by
    intro t hta htu
    exact lt_of_not_ge (fun hle => htu.not_ge (hu.2 ⟨⟨hta,htu.le.trans hus⟩,hle⟩))
  have hzero : G u = 0 := by
    rcases intermediate_value_Icc' hua (hc.mono (Icc_subset_Icc le_rfl hus))
      (show 0 ∈ Icc (G u) (G a) from ⟨hu0,ha.le⟩) with ⟨v,hv,hv0⟩
    rcases hv.2.eq_or_lt with e|hlt
    · exact e ▸ hv0
    · exact ((hpos v hv.1 hlt).ne' hv0).elim
  obtain ⟨d,hd',hd0⟩ := hd u hau hus hzero
  obtain ⟨t,ht,hlt,hgt⟩ := ((left_of_positive_deriv hd' hd0 hzero).and
    ((show ∀ᶠ t in 𝓝[<] u, t < u from self_mem_nhdsWithin).and
      (show ∀ᶠ t in 𝓝[<] u, a < t from nhdsWithin_le_nhds (lt_mem_nhds hau)))).exists
  exact (hpos _ hgt.le hlt).not_ge ht.le


/-- The first forbidden pair in a compact rectangle. This avoids any
global smoothness assumption on the implicitly defined threshold curve. -/
lemma rectangle_exclusion {P Q : ℝ × ℝ → ℝ} {s h : ℝ}
    (hs : 1 ≤ s) (hh : 0 ≤ h)
    (hp : ContinuousOn P (Ici 1 ×ˢ Ici 0))
    (hq : ContinuousOn Q (Ici 1 ×ˢ Ici 0))
    (hleft : ∀ t r, 1 ≤ t → 0 ≤ r → 0 ≤ P (t,r) → Q (t,r) ≤ 0 →
      ∃ u v, 1 ≤ u ∧ u < t ∧ 0 ≤ v ∧ v ≤ r ∧ 0 ≤ P (u,v) ∧ Q (u,v) ≤ 0) :
    0 ≤ P (s,h) → 0 < Q (s,h) := by
  intro h0
  by_contra! h1
  let R := Icc 1 s ×ˢ Icc 0 h
  have hr : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hsub : R ⊆ Ici 1 ×ˢ Ici 0 := fun _ hx => ⟨hx.1.1,hx.2.1⟩
  let S := R ∩ P ⁻¹' Ici 0
  have hc : IsCompact S := hr.of_isClosed_subset
    ((hp.mono hsub).preimage_isClosed_of_isClosed hr.isClosed isClosed_Ici) inter_subset_left
  let T := S ∩ Q ⁻¹' Iic 0
  have ht : IsCompact T := hc.of_isClosed_subset
    ((hq.mono (inter_subset_left.trans hsub)).preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic)
    inter_subset_left
  have hne : T.Nonempty := ⟨(s,h),⟨⟨⟨hs,le_rfl⟩,⟨hh,le_rfl⟩⟩,h0⟩,h1⟩
  obtain ⟨⟨t,r⟩,htr,hmin⟩ := ht.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨⟨⟨⟨ht₁,ht₂⟩,⟨hr₁,hr₂⟩⟩,hP⟩,hQ⟩ := htr
  obtain ⟨u,v,hu,hut,hv,hvr,hp',hq'⟩ := hleft t r ht₁ hr₁ hP hQ
  have hmem : (u,v) ∈ T := ⟨⟨⟨⟨hu,hut.le.trans ht₂⟩,⟨hv,hvr.trans hr₂⟩⟩,hp'⟩,hq'⟩
  exact hut.not_ge (hmin hmem)

/-- Select a slope between the two implicit zero-curve slopes.
If only one constraint is tight, only its derivative matters. -/
lemma choose_slope {p q y z A B : ℝ}
    (hy : 0 < y) (hz : 0 < z)
    (ha : p = 0 → 0 < A) (hb : q = 0 → 0 < B)
    (hc : p = 0 → q = 0 → A < y/z * B) :
    ∃ v, 0 ≤ v ∧ (p = 0 → -y + v*A < 0) ∧ (q = 0 → 0 < -z + v*B) := by
  by_cases hq : q = 0
  · have hb' := hb hq
    by_cases hp : p = 0
    · have ha' := ha hp
      have hlt : z/B < y/A := by
        rw [div_lt_div_iff₀ hb' ha']
        have h := hc hp hq
        rw [div_mul_eq_mul_div] at h
        linarith [(lt_div_iff₀ hz).mp h]
      obtain ⟨v,hv₁,hv₂⟩ := exists_between hlt
      refine ⟨v, ((div_pos hz hb').trans hv₁).le, ?_, ?_⟩
      · intro _
        linarith [(lt_div_iff₀ ha').mp hv₂]
      · intro _
        linarith [(div_lt_iff₀ hb').mp hv₁]
    · obtain ⟨v,hv⟩ := exists_gt (z/B)
      refine ⟨v, ((div_pos hz hb').trans hv).le, fun h => (hp h).elim, ?_⟩
      intro _
      linarith [(div_lt_iff₀ hb').mp hv]
  · exact ⟨0,le_rfl,fun _ => by linarith,fun h => (hq h).elim⟩

end Whole.Transport
end ModuleTransportZero

/-! ## Transport -/
section ModuleTransport
/-! Exponent transport for the two neighboring signed gaps in Lemma 4.
The proof uses the first forbidden pair on a rectangle and the tangent
directions of both zero curves, avoiding a separate implicit-function step. -/

open Set Filter Topology
namespace Whole.Transport

variable {f l : ℝ → ℝ} {s h r a z b h₀ : ℝ}

lemma Regular.line_cont (hr : Regular f r) (hs : 1 < s) (hh : 0 < h) (v : ℝ) :
    ContinuousAt (fun t => lap f t (h + v*(t-s) + r)) s := by
  let path := fun t => (t,h+v*(t-s))
  have hp : ContinuousAt path s := by unfold path; fun_prop
  have hin : Ici 1 ×ˢ Ici 0 ∈ 𝓝 (path s) := by
    simp only [path, sub_self, mul_zero, add_zero]
    exact prod_mem_nhds (Ici_mem_nhds hs) (Ici_mem_nhds hh)
  exact (hr.cont.continuousAt hin).comp hp

lemma Regular.base_negative (hr : Regular f r) (hd : Drops f a)
    (hs : 1 ≤ s) (hsa : s < a) (hh : 0 < h)
    (h0 : lap f 1 (h+r) < 0) : lap f s (h+r) < 0 := by
  have hc : ContinuousOn (fun t => lap f t (h+r)) (Icc 1 s) := by
    have H : ContinuousOn (fun t => (t,h)) (Icc 1 s) := by fun_prop
    exact hr.cont.comp H (fun _ ht => ⟨ht.1,hh.le⟩)
  apply neg_pos.mp
  refine stays_pos (G := fun t => -lap f t (h+r)) hs hc.neg (neg_pos.mpr h0) ?_
  intro t ht ht' hz
  have hz' : lap f t (h+r) = 0 := neg_eq_zero.mp hz
  have hd' := (hr.line t ht h hh hz' 0).neg
  simp only [zero_mul, add_zero, neg_neg] at hd'
  exact ⟨_,hd',hd.pos _ ht (ht'.trans_lt hsa)⟩

lemma Regular.left_pos (hr : Regular f r) (hs : 1 < s) (hh : 0 < h) (v : ℝ)
    (hp : 0 ≤ lap f s (h+r))
    (hv : lap f s (h+r) = 0 → -f s + v*slopeH f s (h+r) < 0) :
    ∀ᶠ t in 𝓝[<] s, 0 < lap f t (h+v*(t-s)+r) := by
  rcases hp.eq_or_lt with he|hlt
  · exact left_of_negative_deriv (hr.line s hs h hh he.symm v) (hv he.symm)
      (by simpa using he.symm)
  · have hp' : 0 < lap f s (h+v*(s-s)+r) := by simpa using hlt
    exact ((hr.line_cont hs hh v).eventually (lt_mem_nhds hp')).filter_mono nhdsWithin_le_nhds

lemma Regular.left_neg (hr : Regular f r) (hs : 1 < s) (hh : 0 < h) (v : ℝ)
    (hp : lap f s (h+r) ≤ 0)
    (hv : lap f s (h+r) = 0 → 0 < -f s + v*slopeH f s (h+r)) :
    ∀ᶠ t in 𝓝[<] s, lap f t (h+v*(t-s)+r) < 0 := by
  rcases hp.eq_or_lt with he|hlt
  · exact left_of_positive_deriv (hr.line s hs h hh he v) (hv he) (by simpa using he)
  · have hp' : lap f s (h+v*(s-s)+r) < 0 := by simpa using hlt
    exact ((hr.line_cont hs hh v).eventually (gt_mem_nhds hp')).filter_mono nhdsWithin_le_nhds

theorem transport_ordered (hd : OrderedDrops f l a z b)
    (hr : Regular f 0) (hk : Regular l b)
    (hh₀ : 0 < h₀) (hfirst : lap f 1 h₀ < 0) (hsecond : 0 < lap l 1 (h₀+b))
    (hs : 1 ≤ s) (hh : 0 ≤ h) :
    0 ≤ lap f s h → 0 < lap l s (h+b) := by
  have hki := hr.ki
  have hmi := hr.mi
  have hcont := hr.cont
  simp only [add_zero] at hki hmi hcont
  apply rectangle_exclusion hs hh hcont hk.cont
  intro t y ht hy hp hq
  change 0 ≤ lap f t y at hp
  change lap l t (y+b) ≤ 0 at hq
  have hta : t < a := lt_of_not_ge
    (fun he => hp.not_gt (hd.high.negative_after he (hki _ ht _ hy)))
  have hbase : lap f t h₀ < 0 := by
    simpa using hr.base_negative hd.high ht hta hh₀ (by simpa using hfirst)
  have hy₀ : h₀ < y := by
    rcases lt_trichotomy h₀ y with hlt|heq|hgt
    · exact hlt
    · subst y
      exact (hp.not_gt hbase).elim
    · exact (hbase.not_ge (hd.high.increase ht hta hgt (hki _ ht _ hy)
        (hki _ ht _ hh₀.le) hp).le).elim
  have ht' : 1 < t := by
    rcases ht.eq_or_lt with he|hlt
    · subst t
      exact (hq.not_gt (hd.low.increase le_rfl hd.low.start (add_lt_add_left hy₀ b)
        (hk.ki _ le_rfl _ hh₀.le) (hk.ki _ le_rfl _ hy) hsecond.le)).elim
    · exact hlt
  have hy' := hh₀.trans hy₀
  have hi := hki t ht y hy
  have hm := hmi t ht' y hy'
  have ki := hk.ki t ht y hy
  have km := hk.mi t ht' y hy'
  obtain ⟨v,hv,hv₁,hv₂⟩ := choose_slope
    (p := lap f t y) (q := lap l t (y+b))
    (hd.high.pos _ ht' hta) (hd.low.pos _ ht' (hta.trans hd.earlier))
    (hd.high.slope_pos ht' hta hi hm)
    (hd.low.slope_pos ht' (hta.trans hd.earlier) ki km)
    (hd.slope_compare ht' hta hi ki hm km)
  have ep := hr.left_pos ht' hy' v (by simpa using hp) (by simpa using hv₁)
  have eq := hk.left_neg ht' hy' v hq hv₂
  have ev : ∀ᶠ u in 𝓝[<] t, 0 < y+v*(u-t) := by
    have hc : ContinuousAt (fun u => y+v*(u-t)) t := by fun_prop
    exact (hc.eventually (lt_mem_nhds (by simpa using hy'))).filter_mono nhdsWithin_le_nhds
  have et : ∀ᶠ u in 𝓝[<] t, 1 < u := nhdsWithin_le_nhds (lt_mem_nhds ht')
  have eu : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  obtain ⟨u,hu,hu',huv,hp',hq'⟩ := (et.and (eu.and (ev.and (ep.and eq)))).exists
  have hle : y+v*(u-t) ≤ y := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hu'.le)]
  exact ⟨u,_,hu.le,hu',huv.le,hle,by simpa using hp'.le,hq'.le⟩

/-- In the notation of the paper g = k - ℓ - 1. The two functions in
the conclusion are D_k(s,h) and D_{k-1}(s,h+b). -/
theorem transport {ι : Type*} {F : ℝ → ℕ → ℝ} {X : ℝ → ι → ℝ} {w : ι → ℝ}
    {M : ℝ} {g : ℕ} (hg : 0 < g) (j : ℕ)
    (he : ∀ t ∈ Ioi 1, EulerData F (X t) w M t) (hM : 0 < M)
    (hb : b < M) (hp : ∀ t ∈ Ioi 1, ∀ n, 0 < F t n)
    (ha : 1 < a) (hra : diffAt F g (j+1) a = 0)
    (hz : 1 < z) (hrz : diffAt F g j z = 0)
    (hlc : StrictAnti (fun n => F z (n+1) / F z n))
    (hr : Regular (diffAt F g (j+1)) 0) (hk : Regular (diffAt F g j) b)
    (hh₀ : 0 < h₀) (hfirst : lap (diffAt F g (j+1)) 1 h₀ < 0)
    (hsecond : 0 < lap (diffAt F g j) 1 (h₀+b))
    (hs : 1 ≤ s) (hh : 0 ≤ h) :
    0 ≤ lap (diffAt F g (j+1)) s h → 0 < lap (diffAt F g j) s (h+b) :=
  transport_ordered (ordered_of_roots he hM hb hp hg j ha hra hz hrz hlc)
    hr hk hh₀ hfirst hsecond hs hh

end Whole.Transport
end ModuleTransport

/-! ## TransportRegular -/
section ModuleTransportRegular
/-! The analytic hypotheses of exponent transport for the actual rough layers.
The only external input here is convergence at s = 1, h = 0 in positive ranks. -/

open Set Filter Topology MeasureTheory
namespace Whole.Transport

variable {m j : ℕ} {s h r : ℝ}

lemma kernel_moment_sub (m g j : ℕ) (s h : ℝ) :
    (fun u => u * kernel (diffAt (P m) g j) s h u) =
    (fun u => u * kernel (fun t => P m t (g+j)) s h u -
      u * kernel (fun t => P m t j) s h u) := by
  funext u
  simp only [kernel,diffAt,gap_add,mul_sub]

lemma BaseSum.slope_diff (hb : BaseSum m) (hm : m.Prime) (g j : ℕ)
    (hs : 1 ≤ s) (hh : 0 < h) :
    slopeH (diffAt (P m) g j) s h = -(moment m (g+j) s h - moment m j s h) := by
  have hc := hb.converges (g+j) hs hh.le
  have hd := hb.converges j hs hh.le
  unfold slopeH
  rw [kernel_moment_sub, integral_sub (rough_kernel_moment_int hm hh hc)
    (rough_kernel_moment_int hm hh hd),rough_kernel_moment hh hc, rough_kernel_moment hh hd]

theorem BaseSum.regular (hb : BaseSum m) (hm : m.Prime) (g : ℕ) (hr : 0 ≤ r)
    (hp : 0 < r ∨ 0 < j) : Regular (diffAt (P m) g j) r := by
  refine ⟨?_,?_,hb.cont_diff hm g hr hp,?_⟩
  · intro s hs h hh
    exact hb.integrable_diff hm g hs (add_nonneg hh hr)
      (hp.imp_left (fun h' => add_pos_of_nonneg_of_pos hh h'))
  · intro s hs h hh
    have hhr := add_pos_of_pos_of_nonneg hh hr
    rw [kernel_moment_sub]
    exact (rough_kernel_moment_int hm hhr (hb.converges _ hs.le hhr.le)).sub
      (rough_kernel_moment_int hm hhr (hb.converges _ hs.le hhr.le))
  · intro s hs h hh hz v
    have hhr := add_pos_of_pos_of_nonneg hh hr
    rw [hb.lap_diff hm g hs.le hhr.le (Or.inl hhr), sub_eq_zero] at hz
    have hd := (U_line m (g+j) hs hh hr v).sub (U_line m j hs hh hr v)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hb.slope_diff hm g j hs.le hhr, diffAt, gap_add, hz]
      ring
    · have hc : ContinuousAt (fun t => h+v*(t-s)+r) s := by fun_prop
      have hv : 0 < h+v*(s-s)+r := by simpa using hhr
      filter_upwards [hc.eventually (lt_mem_nhds hv), lt_mem_nhds hs] with t ht ht'
      exact hb.lap_diff hm g (le_of_lt ht') (le_of_lt ht) (Or.inl ht)

end Whole.Transport
end ModuleTransportRegular

/-! ## Roots -/
section ModuleRoots
namespace Whole
open Set Transport
variable {m j g : ℕ} {s h : ℝ}

theorem baseSum (m : ℕ) : BaseSum m :=
  fun j _ => summable_subtype_iff_indicator.mpr (rough_summable_one m j)

theorem log_prime {p : ℕ} (hp : p.Prime) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

theorem pure_root (hm : m.Prime) (hg : 0 < g) (j : ℕ) :
    ∃ a : ℝ, 1 < a ∧ diffAt (P m) g j a = 0 := by
  obtain ⟨t,ht,ht',hp⟩ := early_positive hm j hg
  have hc : ContinuousOn (diffAt (P m) g j) (Icc t 2) := by
    intro u hu
    obtain ⟨d,hd,_⟩ := (pure_euler hm (ht.trans_le hu.1)).gap_deriv g j
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' ht'.le hc
    (show (0:ℝ) ∈ Icc (diffAt (P m) g j 2) (diffAt (P m) g j t)
      from ⟨late_nonpos hm j g,hp.le⟩)
  exact ⟨a,ht.trans_le ha.1,he⟩

theorem pure_drop (hm : m.Prime) (hg : 0 < g) (j : ℕ) :
    ∃ a, Drops (diffAt (P m) g j) a := by
  obtain ⟨a,ha,he⟩ := pure_root hm hg j
  exact ⟨a,drops_at_root (X := X m) (fun _ ht => pure_euler hm ht) (log_prime hm)
    (fun _ ht => P_pos ht) hg j ha he⟩

theorem strict_later (hm : m.Prime) (hg : 0 < g) (hs : 1 < s) (hh : 0 ≤ h)
    (hp : 0 < h ∨ 0 < j) (hle : P m s (g+j) ≤ P m s j) :
    U m (g+j) s h < U m j s h := by
  obtain ⟨a,hd⟩ := pure_drop hm hg j
  have hsa : a ≤ s := by
    by_contra! hc
    have ht := hd.pos s hs hc
    rw [diffAt,gap_add,sub_pos] at ht
    exact ht.not_ge hle
  have hn := hd.negative_after hsa ((baseSum m).integrable_diff hm g hs.le hh hp)
  rw [(baseSum m).lap_diff hm g hs.le hh hp,sub_neg] at hn
  exact hn

theorem shift_sign (hm : m.Prime) (hg : 0 < g) (hs : 1 ≤ s) (hh : 0 < h)
    {y : ℝ} (hy : h < y) (hle : U m j s h ≤ U m (g+j) s h) :
    U m j s y < U m (g+j) s y := by
  obtain ⟨a,hd⟩ := pure_drop hm hg j
  have hi := (baseSum m).integrable_diff (j := j) hm g hs hh.le (Or.inl hh)
  have hk := (baseSum m).integrable_diff (j := j) hm g hs (hh.trans hy).le (Or.inl (hh.trans hy))
  have hl : 0 ≤ lap (diffAt (P m) g j) s h := by
    rw [(baseSum m).lap_diff hm g hs hh.le (Or.inl hh),sub_nonneg]
    exact hle
  have hsa : s < a := lt_of_not_ge (fun h => (hd.negative_after h hi).not_ge hl)
  have hn := hd.increase hs hsa hy hi hk hl
  rw [(baseSum m).lap_diff hm g hs (hh.trans hy).le (Or.inl (hh.trans hy)),sub_pos] at hn
  exact hn
end Whole
end ModuleRoots

/-! ## SlicesPrime -/
section ModuleSlicesPrime
namespace Whole.Last
variable {I : Set ℕ} {r m : ℕ}

lemma last_prime (sh : Shift I) (hz : 0 ∉ I) (hb : ∃ N, ∀ n ∈ I, rank n < N) :
    Flat I 0 ∨ ∃ r m : ℕ, r.Prime ∧ m.Prime ∧ r < m ∧
      (∀ p : ℕ, p.Prime → r < p → m ≤ p) ∧ Flat I r ∧
      ∃ u : ℕ, m*u ∈ I ∧ r*u ∉ I := by
  classical
  have ev := flat_eventually sh hz hb
  let a := Nat.find ev
  have ha : Flat I a := Nat.find_spec ev
  by_cases h0 : a = 0
  · exact Or.inl (h0 ▸ ha)
  have no : ¬ Flat I (a-1) := Nat.find_min ev (show a-1 < a by omega)
  unfold Flat at no
  push Not at no
  obtain ⟨p,q,u,hp,hq,hl,hr,hpu,hqu⟩ := no
  have hqp : q < p := by
    rcases lt_trichotomy q p with h|e|h
    · exact h
    · exact (hqu (e.symm ▸ hpu)).elim
    · exact (hqu (sh hp hq h hpu)).elim
  have eq : a = q := by
    by_contra h
    exact hqu (ha p q u hp hq (by omega) (by omega) hpu)
  rw [eq] at ha
  have ex : ∃ m : ℕ, m.Prime ∧ q < m := ⟨p,hp,hqp⟩
  obtain ⟨hm,hqm⟩ := Nat.find_spec ex
  exact Or.inr ⟨q,Nat.find ex,hq,hm,hqm,fun l lp lt => Nat.find_min' ex ⟨lp,lt⟩,
    ha,u,ha p _ u hp hm hqp hqm hpu,hqu⟩

def Profile (I : Set ℕ) (m : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ (d x j : ℕ), x ∈ rough m j → (d*x ∈ I ↔ j < K d)

lemma profile_exists (hm : m.Prime) (hrm : r < m) (fl : Flat I r)
    (hi : IdealOK I) (hb : ∃ N, ∀ n ∈ I, rank n < N) :
    ∃ K, Profile I m K := by
  classical
  obtain ⟨N,hN⟩ := hb
  have miss : ∀ d : ℕ, ∃ j : ℕ, d*m^j ∉ I := by
    intro d
    refine ⟨N,fun hin => ?_⟩
    have hd : d ≠ 0 := by rintro rfl; simp [hi.1] at hin
    have hN' := hN _ hin
    rw [rank_mul hd (pow_ne_zero _ hm.ne_zero),rank_pow hm] at hN'
    omega
  refine ⟨fun d => Nat.find (miss d), fun d x j hx => ?_⟩
  have same : ∀ {a b : ℕ}, a ∈ rough m j → b ∈ rough m j → d*a ∈ I → d*b ∈ I := by
    intro a b ha hbb
    apply replace_all ha.1 hbb.1
    exact fun p q u hp hq hpa hqb => fl p q u hp hq
      (lt_of_lt_of_le hrm (ha.2 _ hp hpa)) (lt_of_lt_of_le hrm (hbb.2 _ hq hqb))
  constructor
  · intro h
    by_contra! hle
    exact Nat.find_spec (miss d) (hi.2.2 (same hx (rough_pow hm j) h)
      (Nat.mul_dvd_mul_left d (pow_dvd_pow m hle)))
  intro hj
  exact same (rough_pow hm j) hx (by by_contra h; exact Nat.find_min (miss d) hj h)

lemma flat_whole (fl : Flat I 0) (hi : IdealOK I) (hb : ∃ N, ∀ n ∈ I, rank n < N) :
    ∃ j, 1 ≤ j ∧ boundary I = layer j := by
  obtain ⟨K,hK⟩ := profile_exists Nat.prime_two (by decide : 0 < 2) fl hi hb
  have he (x : ℕ) (hx : x ≠ 0) : x ∈ I ↔ rank x < K 1 := by
    simpa only [one_mul] using hK 1 x (rank x) ⟨⟨hx,rfl⟩,fun p hp _ => hp.two_le⟩
  have hk : 1 ≤ K 1 := by
    have hr := (he 1 one_ne_zero).mp hi.2.1
    omega
  refine ⟨K 1,hk,?_⟩
  ext x
  constructor
  · intro hx
    have h1 : x ≠ 1 := by rintro rfl; exact hx.2 hi.2.1
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd := right_ne_zero_of_mul hx.1.1
    have hlo := (he d hd).mp (hx.1.2 p d hp rfl)
    have hhi := mt (he _ hx.1.1).mpr hx.2
    refine ⟨hx.1.1,?_⟩
    rw [rank_prime hp hd] at hhi ⊢
    omega
  intro hx
  have hr := hx.2
  refine ⟨⟨hx.1,?_⟩, fun h => (lt_irrefl _ (hr ▸ (he x hx.1).mp h))⟩
  intro p d hp e
  subst x
  have hd := right_ne_zero_of_mul hx.1
  rw [rank_prime hp hd] at hr
  exact (he d hd).mpr (by omega)

/-- Only the two heights, the common rough cutoff and the heights after
removing a factor of d are needed for the two ideal modifications. -/
structure Gap (I : Set ℕ) (r m d ℓ k : ℕ) : Prop where
  hr : r.Prime
  hm : m.Prime
  lt : r < m
  next : ∀ p : ℕ, p.Prime → r < p → m ≤ p
  hd : d ≠ 0
  gap : ℓ + 1 < k
  lower : ∀ {x j : ℕ}, x ∈ rough m j → (d*x ∈ I ↔ j < k)
  upper : ∀ {x j : ℕ}, x ∈ rough m j → (r*d*x ∈ I ↔ j < ℓ)
  base : ∀ {p a x j : ℕ}, p.Prime → d = p*a → x ∈ rough m j → j < k → r*a*x ∈ I

lemma gap_exists (sh : Shift I) (hi : IdealOK I) (hb : ∃ N, ∀ n ∈ I, rank n < N)
    (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (next : ∀ p : ℕ, p.Prime → r < p → m ≤ p)
    (fl : Flat I r) (bad : ∃ u : ℕ, m*u ∈ I ∧ r*u ∉ I) :
    ∃ d ℓ k : ℕ, Gap I r m d ℓ k := by
  classical
  obtain ⟨K,hK⟩ := profile_exists hm hrm fl hi hb
  have ex : ∃ d : ℕ, K (r*d) + 1 < K d := by
    obtain ⟨u,hmu,hru⟩ := bad
    have h1 : 1 < K u := (hK u _ 1 (rough_pow hm 1)).mp (by simpa [mul_comm])
    have h0 : ¬ 0 < K (r*u) := fun h => hru (by
      simpa using (hK (r*u) _ 0 (rough_pow hm 0)).mpr h)
    exact ⟨u,by omega⟩
  let d := Nat.find ex
  have gap : K (r*d) + 1 < K d := Nat.find_spec ex
  have hd : d ≠ 0 := by
    have h : d*m^0 ∈ I := (hK d _ 0 (rough_pow hm 0)).mpr (by omega)
    intro e
    simp [e,hi.1] at h
  refine ⟨d,K (r*d),K d,hr,hm,hrm,next,hd,gap,fun hx => hK d _ _ hx,
    fun hx => hK (r*d) _ _ hx,?_⟩
  intro p a x j hp e hx hj
  have ha : a ≠ 0 := right_ne_zero_of_mul (e ▸ hd : p*a ≠ 0)
  have had : a < d := by
    rw [e]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ha) hp.one_lt
  have hmin : ¬ K (r*a)+1 < K a := Nat.find_min ex had
  have hda : j+1 < K a := by
    have h : d*x ∈ I := (hK d _ _ hx).mpr hj
    rw [e, mul_assoc] at h
    rcases lt_or_ge p m with hl|hl
    · have h' := sh hp hm hl h
      rw [mul_left_comm] at h'
      exact (hK a _ _ (rough_mul hm le_rfl hx)).mp h'
    · rw [mul_left_comm] at h
      exact (hK a _ _ (rough_mul hp hl hx)).mp h
  exact (hK (r*a) _ _ hx).mpr (by omega)

end Whole.Last
end ModuleSlicesPrime

/-! ## SlicesChanges -/
section ModuleSlicesChanges
/-! The two changes of ideal. We compare their boundaries directly.
This cancels unchanged summands before taking any infinite sum. -/

namespace Whole.Last
variable {I J : Set ℕ} {w : ℕ → ℝ} {r m d ℓ k t x y j p : ℕ}

lemma down_parents (h : I ⊆ parents I) : Down I := by
  rintro n d hn ⟨u,rfl⟩
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases e : u = 1
    · simpa [e] using hn
    obtain ⟨p,hp,v,rfl⟩ := Nat.exists_prime_and_dvd e
    have hv := right_ne_zero_of_mul (right_ne_zero_of_mul (h hn).1)
    exact ih v (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hv) hp.one_lt)
      ((h hn).2 p (d*v) hp (mul_left_comm d p v))

lemma parent_of_down (hi : IdealOK I) : I ⊆ parents I := by
  intro n hn
  refine ⟨fun h => hi.1 (h ▸ hn), fun p d _ e => ?_⟩
  exact hi.2.2 hn (by rw [e]; exact Nat.dvd_mul_left ..)

lemma parent_mono (h : I ⊆ J) : parents I ⊆ parents J :=
  fun _ hn => ⟨hn.1, fun p d hp e => h (hn.2 p d hp e)⟩

lemma low_block (g : Gap I r m d ℓ k) (sh : Shift I)
    (hp : p.Prime) (hx : x ∈ rough m j) (hj : ℓ ≤ j)
    (h : p*(d*x) ∈ I) : m ≤ p := by
  by_contra! hl
  have hpr : p ≤ r := le_of_not_gt (fun e => hl.not_ge (g.next p hp e))
  have h' : r*(d*x) ∈ I := by
    rcases hpr.eq_or_lt with e|e
    · rwa [← e]
    exact sh hp g.hr e h
  rw [← mul_assoc] at h'
  exact hj.not_gt ((g.upper hx).mp h')

/-- Delete d times every rough layer of rank at least t. Layers of rank
at least k are already outside I. -/
def del (I : Set ℕ) (m d t : ℕ) : Set ℕ :=
  I \ {n | ∃ (x j : ℕ), x ∈ rough m j ∧ t ≤ j ∧ d*x = n}

/-- Add rd times every rough layer below t. Layers below ℓ are already in I. -/
def add (I : Set ℕ) (m d t : ℕ) : Set ℕ :=
  I ∪ {n | ∃ (x j : ℕ), x ∈ rough m j ∧ j < t ∧ d*x = n}

lemma del_ok (g : Gap I r m d ℓ k) (hi : IdealOK I) (sh : Shift I) (ht : ℓ < t) :
    IdealOK (del I m d t) := by
  refine ⟨fun h => hi.1 h.1,⟨hi.2.1,?_⟩, down_parents ?_⟩
  · rintro ⟨x,j,hx,hj,e⟩
    have hr := congrArg rank e
    rw [rank_mul g.hd hx.1.1, hx.1.2] at hr
    have h1 : rank 1 = 0 := by simp [rank]
    omega
  intro n hn
  have hs := parent_of_down hi hn.1
  refine ⟨hs.1, fun p a hp e => ⟨hs.2 p a hp e,?_⟩⟩
  rintro ⟨x,j,hx,hj,rfl⟩
  subst n
  have hmp := low_block g sh hp hx (by omega) hn.1
  exact hn.2 ⟨p*x,j+1,rough_mul hp hmp hx,by omega,mul_left_comm ..⟩

lemma del_new (g : Gap I r m d ℓ k) (hi : IdealOK I) (ht : t < k) :
    (fun x => d*x) '' rough m t ⊆ boundary (del I m d t) \ boundary I := by
  rintro n ⟨x,hx,rfl⟩
  have hin := (g.lower hx).mpr ht
  have hs := parent_of_down hi hin
  refine ⟨⟨⟨hs.1,?_⟩,fun h => h.2 ⟨x,t,hx,le_rfl,rfl⟩⟩,fun h => h.2 hin⟩
  intro p a hp e
  refine ⟨hs.2 p a hp e,?_⟩
  rintro ⟨y,j,hy,hj,rfl⟩
  have hr := congrArg rank e
  rw [rank_mul g.hd hx.1.1,hx.1.2,rank_prime hp (mul_ne_zero g.hd hy.1.1),
    rank_mul g.hd hy.1.1,hy.1.2] at hr
  omega

lemma del_old (g : Gap I r m d ℓ k) (sh : Shift I) (ht : ℓ < t) :
    boundary I \ boundary (del I m d t) ⊆ (fun x => d*x) '' rough m k := by
  rintro n ⟨hn,hn'⟩
  have hex : ∃ p a : ℕ, p.Prime ∧ n = p*a ∧ a ∉ del I m d t := by
    by_contra! h
    exact hn' ⟨⟨hn.1.1,fun p a hp e => h p a hp e⟩,fun h => hn.2 h.1⟩
  obtain ⟨p,a,hp,rfl,ha⟩ := hex
  have hai := hn.1.2 p a hp rfl
  have he : ∃ x j : ℕ, x ∈ rough m j ∧ t ≤ j ∧ d*x = a := by
    by_contra h
    exact ha ⟨hai,h⟩
  obtain ⟨x,j,hx,hj,rfl⟩ := he
  have hjk := (g.lower hx).mp hai
  have hmp : m ≤ p := by
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨q,b,hq,_,rfl,hb⟩ := rough_split hx
      apply low_block g sh hp hb (by omega)
      exact hn.1.2 q _ hq (by ac_rfl)
  have hpx := rough_mul hp hmp hx
  have hkj : ¬ j+1 < k := fun h => hn.2 (by
    rw [mul_left_comm]
    exact (g.lower hpx).mpr h)
  have e : j+1 = k := by omega
  exact ⟨p*x,e ▸ hpx,mul_left_comm ..⟩

theorem deletion (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (hi : IdealOK I) (ho : Optimal w I)
    (sh : Shift I) (g : Gap I r m d ℓ k) (ht : ℓ < t) (ht' : t < k) :
    mass w ((fun x => d*x) '' rough m t) ≤ mass w ((fun x => d*x) '' rough m k) :=
  mass_swap hw hn hi ho (del_ok g hi sh ht) (del_new g hi ht') (del_old g sh ht)

/-- Parents of rd times a rough layer. Removing r or any prime in d
leads to the old ideal, and removing a rough prime leads to the addition. -/
lemma add_parent (g : Gap I r m d ℓ k) (ht : t < k) (hx : x ∈ rough m j) (hj : j ≤ t) :
    r*d*x ∈ parents (add I m (r*d) t) := by
  refine ⟨mul_ne_zero (mul_ne_zero g.hr.ne_zero g.hd) hx.1.1,?_⟩
  intro p a hp e
  have hd : p ∣ r*d*x := ⟨a,e⟩
  rcases hp.dvd_mul.mp hd with hd|hd
  · left
    rcases hp.dvd_mul.mp hd with hp'|hp'
    · have ep := (Nat.prime_dvd_prime_iff_eq hp g.hr).mp hp'
      subst p
      rw [mul_assoc] at e
      rw [← Nat.mul_left_cancel g.hr.pos e]
      exact (g.lower hx).mpr (by omega)
    obtain ⟨b,hb⟩ := hp'
    have ea : a = r*b*x := Nat.mul_left_cancel hp.pos (by rw [← e,hb]; ac_rfl)
    rw [ea]
    exact g.base hp hb hx (by omega)
  obtain ⟨b,hb⟩ := hd
  have ea : a = r*d*b := Nat.mul_left_cancel hp.pos (by rw [← e,hb]; ac_rfl)
  have hn : b ≠ 0 := right_ne_zero_of_mul (hb ▸ hx.1.1 : p*b ≠ 0)
  have hr := hx.1.2
  rw [hb,rank_prime hp hn] at hr
  exact Or.inr ⟨b,rank b,⟨⟨hn,rfl⟩,fun q hq h => hx.2 q hq (by
    rw [hb]; exact dvd_trans h (Nat.dvd_mul_left ..))⟩,by omega,ea.symm⟩

lemma add_ok (g : Gap I r m d ℓ k) (hi : IdealOK I) (ht : t < k) :
    IdealOK (add I m (r*d) t) := by
  refine ⟨?_,Or.inl hi.2.1,down_parents ?_⟩
  · rintro (h|⟨x,_,hx,_,e⟩)
    · exact hi.1 h
    exact mul_ne_zero (mul_ne_zero g.hr.ne_zero g.hd) hx.1.1 e
  rintro n (h|⟨x,j,hx,hj,rfl⟩)
  · exact parent_mono (fun _ h => Or.inl h) (parent_of_down hi h)
  exact add_parent g ht hx hj.le

lemma old_parent_bound (g : Gap I r m d ℓ k) (hx : x ∈ rough m j)
    (h : r*d*x ∈ parents I) : j ≤ ℓ := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨p,a,hp,_,rfl,ha⟩ := rough_split hx
    have h' := (g.upper ha).mp (h.2 p _ hp (mul_left_comm ..))
    omega

lemma add_new (g : Gap I r m d ℓ k) (ht : ℓ < t) (ht' : t < k) :
    (fun x => r*d*x) '' rough m t ⊆ boundary (add I m (r*d) t) \ boundary I := by
  rintro n ⟨x,hx,rfl⟩
  refine ⟨⟨add_parent g ht' hx le_rfl,?_⟩, fun h => ht.not_ge (old_parent_bound g hx h.1)⟩
  rintro (h|⟨y,j,hy,hj,e⟩)
  · exact ht.asymm ((g.upper hx).mp h)
  have e' := Nat.mul_left_cancel (Nat.mul_pos g.hr.pos (Nat.pos_of_ne_zero g.hd)) e
  have hr := congrArg rank e'
  rw [hy.1.2,hx.1.2] at hr
  omega

lemma add_old (g : Gap I r m d ℓ k) (t : ℕ) :
    boundary I \ boundary (add I m (r*d) t) ⊆ (fun x => r*d*x) '' rough m ℓ := by
  rintro n ⟨hn,hn'⟩
  have h : n ∈ add I m (r*d) t := by
    by_contra h
    exact hn' ⟨parent_mono (fun _ h => Or.inl h) hn.1,h⟩
  rcases h with h|⟨x,j,hx,_,rfl⟩
  · exact (hn.2 h).elim
  have hle := old_parent_bound g hx hn.1
  have hge := mt (g.upper hx).mpr hn.2
  have e : j = ℓ := by omega
  exact ⟨x,e ▸ hx,rfl⟩

theorem addition (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (hi : IdealOK I) (ho : Optimal w I)
    (g : Gap I r m d ℓ k) (ht : ℓ < t) (ht' : t < k) :
    mass w ((fun x => r*d*x) '' rough m t) ≤ mass w ((fun x => r*d*x) '' rough m ℓ) :=
  mass_swap hw hn hi ho (add_ok g hi ht') (add_new g ht ht') (add_old g t)

end Whole.Last
end ModuleSlicesChanges

/-! ## Slices -/
section ModuleSlices
/-!
Last change of prime. A bounded shifted optimal ideal either has a complete
layer as boundary or gives the two simultaneous inequalities on rough layers.
-/

namespace Whole
open Last

private theorem cancel_rough {s h : ℝ} {d m a b : ℕ}
    (hs : 1 < s) (hh : 0 ≤ h) (hd : d ≠ 0)
    (le : mass (wt s h) ((fun x => d*x) '' rough m a) ≤
      mass (wt s h) ((fun x => d*x) '' rough m b)) :
    U m a s (h+Real.log d) ≤ U m b s (h+Real.log d) := by
  rw [mass_rough hs hh hd, mass_rough hs hh hd] at le
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  exact le_of_mul_le_mul_left le (Real.rpow_pos_of_pos hd' _)

theorem whole_or_forbidden {s h : ℝ} {I : Set ℕ}
    (hs : 1 < s) (hh : 0 ≤ h) (hw : Summable (wt s h)) (hn : ∀ n, 0 ≤ wt s h n)
    (hi : IdealOK I) (ho : Optimal (wt s h) I) (sh : Shift I)
    (hb : ∃ N, ∀ n ∈ I, rank n < N) :
    (∃ j, 1 ≤ j ∧ boundary I = layer j) ∨
      ∃ r m ℓ k : ℕ, ∃ y : ℝ, r.Prime ∧ m.Prime ∧ r < m ∧
        (∀ p : ℕ, p.Prime → r < p → m ≤ p) ∧ ℓ + 1 < k ∧ 0 ≤ y ∧
        U m (ℓ+1) s y ≤ U m k s y ∧ U m (k-1) s (y+Real.log r) ≤ U m ℓ s (y+Real.log r) := by
  rcases last_prime sh hi.1 hb with hfl|⟨r,m,hr,hm,hrm,hnext,hfl,hbad⟩
  · exact Or.inl (flat_whole hfl hi hb)
  obtain ⟨d,ℓ,k,g⟩ := gap_exists sh hi hb hr hm hrm hnext hfl hbad
  have gap := g.gap
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr g.hd))
  refine Or.inr ⟨r,m,ℓ,k,h+Real.log d,hr,hm,hrm,hnext,gap,add_nonneg hh hlog,?_,?_⟩
  · exact cancel_rough hs hh g.hd (deletion hw hn hi ho sh g (by omega) gap)
  have le := cancel_rough hs hh (mul_ne_zero hr.ne_zero g.hd)
    (addition (t := k-1) hw hn hi ho g (by omega) (by omega))
  have he : h + Real.log (↑(r*d) : ℝ) = h + Real.log d + Real.log r := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hr.ne_zero)
      (Nat.cast_ne_zero.mpr g.hd)]
    ac_rfl
  rwa [he] at le

end Whole
end ModuleSlices

/-! ## Ideal -/
section ModuleIdeal
open Set
namespace Whole

variable {I A : Set ℕ} {w : ℕ → ℝ}

/-- Every proper divisor of a number passing the parent test lies in the ideal. -/
theorem parent_mem (hd : Down I) {n m : ℕ} (hn : n ∈ parents I) (dvd : m ∣ n) (ne : m ≠ n) :
    m ∈ I := by
  obtain ⟨k,e⟩ := dvd
  have e1 : k ≠ 1 := fun a => ne (by rw [e,a,mul_one])
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd e1
  apply hd (hn.2 p (b*m) hp (by rw [e,hb]; ring))
  exact Nat.dvd_mul_left m b

theorem boundary_primitive (hi : IdealOK I) : Primitive (boundary I) := by
  constructor
  · intro n hn
    have := hn.1.1
    have e : n ≠ 1 := fun h => hn.2 (h.symm ▸ hi.2.1)
    omega
  intro m hm n hn dvd
  by_contra e
  exact hm.2 (parent_mem hi.2.2 hn.1 dvd e)

def below (A : Set ℕ) : Set ℕ :=
  {d | d = 1 ∨ ∃ n ∈ A, d ∣ n ∧ d ≠ n}

theorem below_ok (ha : Primitive A) : IdealOK (below A) := by
  refine ⟨?_, Or.inl rfl, ?_⟩
  · rintro (e | ⟨n, hn, h, _⟩)
    · omega
    have := ha.1 n hn
    have : n = 0 := zero_dvd_iff.mp h
    omega
  · intro n d hn hd
    rcases hn with e | ⟨m, hm, h, ne⟩
    · left
      exact Nat.dvd_one.mp (e ▸ hd)
    right
    exact ⟨m,hm,dvd_trans hd h,fun he => ne (Nat.dvd_antisymm h (he ▸ hd))⟩

theorem below_subset (ha : Primitive A) : A ⊆ boundary (below A) := by
  intro n hn
  have hn2 := ha.1 n hn
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro p d hp e
    have hd : d ≠ 0 := by intro h; simp [h] at e; omega
    have lt := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hd)
    rw [one_mul, ← e] at lt
    exact Or.inr ⟨n,hn, e.symm ▸ Nat.dvd_mul_left d p, lt.ne⟩
  · rintro (e | ⟨m,hm,dvd,ne⟩)
    · omega
    exact ne (ha.2 _ hn _ hm dvd)

theorem below_opt (hw : Summable w) (hn : ∀ n, 0 ≤ w n) (ha : Wins w A) : Optimal w (below A) := by
  intro J hj
  rw [value_boundary hw hj, value_boundary hw (below_ok ha.1)]
  exact (ha.2 _ (boundary_primitive hj)).trans (mass_mono hw hn (below_subset ha.1))

theorem below_eq (hw : Summable w) (hp : ∀ n, 2 ≤ n → 0 < w n) (ha : Wins w A) :
    boundary (below A) = A := by
  have sub := below_subset ha.1
  refine Set.Subset.antisymm (fun n h => ?_) sub
  by_contra hn
  apply not_lt_of_ge (ha.2 _ (boundary_primitive (below_ok ha.1)))
  apply (hw.indicator A).tsum_lt_tsum (i := n) _ _ (hw.indicator _)
  · intro i
    by_cases hi : i ∈ A
    · simp [hi, sub hi]
    by_cases hb : i ∈ boundary (below A)
    · simp [hi,hb,(hp i ((boundary_primitive (below_ok ha.1)).1 i hb)).le]
    simp [hi,hb]
  · simp [h,hn,hp n ((boundary_primitive (below_ok ha.1)).1 n h)]
end Whole
end ModuleIdeal

/-! ## Compression -/
section ModuleCompression
open Set
namespace Whole
variable {p q : ℕ} {s h : ℝ} {I A : Set ℕ}

private theorem reweight (hh : 0 ≤ h) (hp : p.Prime) (hq : q.Prime) (s : ℝ)
    (S : Set ℕ) (hz : 0 ∉ S) :
    (fun i => ratio s h p q i * S.indicator (wt s h ∘ (p * ·)) i) =
      S.indicator (wt s h ∘ (q * ·)) := by
  ext i
  by_cases e : i ∈ S
  · rw [indicator_of_mem e,indicator_of_mem e]
    exact ratio_eq s hh hp hq (fun z => hz (z ▸ e))
  simp [e]

theorem compress_optimal (hs : 1 < s) (hh : 0 ≤ h) (hi : IdealOK I)
    (ho : Optimal (wt s h) I) : Shift I := by
  intro p q u hp hq pq pu
  by_contra qu
  have hw := wt_summable hs hh
  have hn := wt_nonneg s hh
  let T := alt I p q
  let C := lost I p q
  have tu : u ∈ T := ⟨pu,qu⟩
  have tz : 0 ∉ T := fun a => hi.1 (by simpa using a.1)
  have cz : 0 ∉ C := fun a => a.1.1 (mul_zero _)
  have uz : 0 < u := Nat.pos_of_ne_zero (fun z => tz (z ▸ tu))
  let R := ratio s h p q
  let f := T.indicator (wt s h ∘ (p * ·))
  let g := C.indicator (wt s h ∘ (p * ·))
  have sf : Summable f := (hw.comp_injective (mul_inj hp.pos)).indicator _
  have sg : Summable g := (hw.comp_injective (mul_inj hp.pos)).indicator _
  have fnn : ∀ i, 0 ≤ f i := Set.indicator_nonneg (fun _ _ => hn _)
  have gnn : ∀ i, 0 ≤ g i := Set.indicator_nonneg (fun _ _ => hn _)
  have sn : Summable (fun i => R (2*i) * f i) :=
    (sf.mul_left ((q:ℝ)^(-s) / (p:ℝ)^(-s))).of_nonneg_of_le
      (fun i => mul_nonneg (ratio_nonneg s hh p q _) (fnn i))
      (fun i => mul_le_mul_of_nonneg_right (ratio_bound s hh hp pq _) (fnn i))
  have sc : Summable (fun i => R i * g i) := by
    unfold R g
    rw [reweight hh hp hq s C cz]
    exact (hw.comp_injective (mul_inj hq.pos)).indicator _
  have tr := transport_tails (u := (2 * ·)) (v := id) sf sg fnn gnn (ratio_nonneg s hh p q)
    (ratio_mono s hh hp pq) (exchange_tail hw hn hi ho hp q) sn sc
  have su : Summable (fun i => R i * f i) := by
    unfold R f
    rw [reweight hh hp hq s T tz]
    exact (hw.comp_injective (mul_inj hq.pos)).indicator _
  have lt : (∑' i, R i * f i) < ∑' i, R (2*i) * f i := by
    apply su.tsum_lt_tsum (i := u) _ _ sn
    · exact fun i => mul_le_mul_of_nonneg_right (ratio_mono s hh hp pq (by omega)) (fnn i)
    · have lp : Real.log u < Real.log ((2*u : ℕ) : ℝ) :=
        Real.log_lt_log (by exact_mod_cast uz) (by exact_mod_cast (show u < 2*u by omega))
      apply mul_lt_mul_of_pos_right (ratio_step s hh hp pq lp)
      unfold f
      rw [indicator_of_mem tu]
      exact wt_pos s hh (hp.two_le.trans (Nat.le_mul_of_pos_right p uz))
  have contra : (∑' i, R i * f i) < ∑' i, R i * g i := lt.trans_le tr
  unfold R f g at contra
  rw [reweight hh hp hq s T tz, reweight hh hp hq s C cz] at contra
  exact (not_lt_of_ge (exchange_gain hw hn hi ho hp hq)) contra

theorem winning_ideal (hs : 1 < s) (hh : 0 ≤ h) (ha : Wins (wt s h) A) :
    IdealOK (below A) ∧ Optimal (wt s h) (below A) ∧ Shift (below A) ∧ boundary (below A) = A := by
  have hw := wt_summable hs hh
  have hi := below_ok ha.1
  have ho := below_opt hw (wt_nonneg s hh) ha
  exact ⟨hi, ho, compress_optimal hs hh hi ho,
     below_eq hw (fun _ h2 => wt_pos s hh h2) ha⟩
end Whole
end ModuleCompression

/-! ## Existence -/
section ModuleExistence
open Set
namespace Whole
private def pick (f : ℕ → Bool) := {n | f n = true}

private theorem closed_all {X : Type} [TopologicalSpace X] (P : X → ℕ → Prop)
    (h : ∀ n, IsClosed {f : X | P f n}) : IsClosed {f : X | ∀ n, P f n} := by
  simp only [Set.setOf_forall]
  exact isClosed_iInter h

private theorem primitive_closed : IsClosed {f : ℕ → Bool | Primitive (pick f)} := by
  unfold Primitive
  rw [Set.setOf_and]
  apply IsClosed.inter
  · apply closed_all
    intro n
    exact (isClopen_discrete {b : Bool | b = true → 2 ≤ n}).1.preimage (continuous_apply (A := fun _ : ℕ => Bool) n)
  · have hh : {f : ℕ → Bool | ∀ m ∈ pick f, ∀ n ∈ pick f, m ∣ n → m = n} =
        {f : ℕ → Bool | ∀ m n, f m = true → f n = true → m ∣ n → m = n} := by
      ext f
      simp only [pick, mem_setOf_eq]
      exact ⟨fun h m n hm => h m hm n, fun h m hm n => h m n hm⟩
    rw [hh]
    apply closed_all
    intro m
    apply closed_all
    intro n
    exact (isClopen_discrete {b : Bool × Bool | b.1 = true → b.2 = true → m ∣ n → m = n}).1.preimage
      ((continuous_apply (A := fun _ : ℕ => Bool) m).prodMk (continuous_apply (A := fun _ : ℕ => Bool) n))

theorem exists_winner {w : ℕ → ℝ} (hw : Summable w) (hn : ∀ n, 0 ≤ w n) :
    ∃ A : Set ℕ, Wins w A := by
  classical
  have hc : Continuous (fun f => mass w (pick f)) := by
    unfold mass
    refine continuous_tsum (f := fun n f => (pick f).indicator w n) ?_ hw ?_
    · intro n
      let g : Bool → ℝ := fun b => if b = true then w n else 0
      have h : Continuous g := continuous_of_discreteTopology
      convert h.comp (continuous_apply (A := fun _ : ℕ => Bool) n) using 1
      ext f
      simp [pick, g, indicator_apply]
    · intro n f
      by_cases e : n ∈ pick f
      · simp [e,Real.norm_of_nonneg (hn n)]
      simp [e,hn]
  have ne : {f : ℕ → Bool | Primitive (pick f)}.Nonempty := by
    exact ⟨fun _ => false, by simp [Primitive,pick]⟩
  obtain ⟨f,hf,hmax⟩ := primitive_closed.isCompact.exists_isMaxOn ne hc.continuousOn
  refine ⟨pick f,hf,?_⟩
  intro B hb
  let g : ℕ → Bool := fun n => decide (n ∈ B)
  have hg : pick g = B := by ext; simp [pick, g]
  rw [← hg]
  exact hmax (show Primitive (pick g) by rwa [hg])
end Whole
end ModuleExistence

/-! ## RankBudget -/
section ModuleRankBudget
open Set
namespace Whole.Rank
variable {s h : ℝ} {I D E : Set ℕ} {N p n x : ℕ}

theorem child_weight (s : ℝ) (hh : 0 ≤ h) (hp : p.Prime) (hx : 2 ≤ x) :
    wt s h (p*x) ≤ (p:ℝ)^(-s) * wt s h x := by
  have h1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hd := add_pos_of_nonneg_of_pos hh (Real.log_pos h1)
  have e : (x:ℝ) ≤ (p:ℝ)*x := by exact_mod_cast Nat.le_mul_of_pos_left _ hp.pos
  unfold wt
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hd
    (add_le_add_right (Real.log_le_log (by linarith) e) _)

def zetaBudget (s : ℝ) := ∑' n : ℕ, (n:ℝ)^(-s)

theorem child_total (hs : 1 < s) (hh : 0 ≤ h) (hx : 2 ≤ x)
    (big : 4 * zetaBudget s ≤ rank x) (L : ℕ) :
    (∑ p ∈ primeRange L, charge s h E (p*x) p) ≤ (3/4 : ℝ) * wt s h x := by
  have hw := wt_nonneg s hh x
  have hxp : x ≠ 0 := by omega
  have e (p : ℕ) (hp : p ∈ primeRange L) :
      charge s h E (p*x) p ≤ ((p:ℝ)^(-s) + (x.factorization p : ℝ)/2) *
        (wt s h x / (rank x + 1)) := by
    have hpp := (Finset.mem_filter.mp hp).2
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp2 : (p:ℝ)^(-s) ≤ 1/2 := calc
      _ ≤ (p:ℝ)^(-(1:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := by
        rw [Real.rpow_neg_one, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) htwo
    have hfac : (p*x).factorization p = x.factorization p + 1 := by
      rw [Nat.factorization_mul hpp.ne_zero hxp, hpp.factorization]
      simp [Nat.add_comm]
    have hi : E.indicator (wt s h) (p*x) ≤ (p:ℝ)^(-s)*wt s h x := by
      by_cases he : p*x ∈ E
      · rw [indicator_of_mem he]; exact child_weight s hh hpp hx
      rw [indicator_of_notMem he]
      positivity
    unfold charge
    rw [Last.rank_prime hpp hxp, hfac, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((x.factorization p : ℝ)+1)*(((p:ℝ)^(-s)*wt s h x)/(rank x + 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (by positivity)) (by positivity)
      _ = (((x.factorization p : ℝ)+1)*(p:ℝ)^(-s))*(wt s h x / (rank x + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg (α := ℝ) (x.factorization p))])
        (by positivity)
  refine (Finset.sum_le_sum e).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hζ : ∑ p ∈ primeRange L, (p:ℝ)^(-s) ≤ zetaBudget s :=
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).sum_le_tsum _ (by intros; positivity)
  have hr := count_le x (primeRange L)
  have a : (∑ p ∈ primeRange L, (p:ℝ)^(-s)) +
      (∑ p ∈ primeRange L, (x.factorization p:ℝ))*(2:ℝ)⁻¹ ≤ (3/4) * (rank x + 1) := by
    linarith
  refine (mul_le_mul_of_nonneg_right a (show 0 ≤ wt s h x * ((rank x:ℝ) + 1)⁻¹ by positivity)).trans ?_
  have nz : (rank x:ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linarith

end Whole.Rank
end ModuleRankBudget

/-! ## Bounded -/
section ModuleBounded
open Set
namespace Whole.Rank
variable {s h : ℝ} {I D E : Set ℕ} {N p n x : ℕ}

theorem loss_bound (hs : 1 < s) (hh : 0 ≤ h) (hd : ∀ x ∈ D, 2 ≤ x ∧ 4*zetaBudget s ≤ rank x)
    (he : ∀ n ∈ E, n ≠ 0 ∧ 0 < rank n)
    (he' : ∀ p x : ℕ, p.Prime → p*x ∈ E → x ∈ D) :
    mass (wt s h) E ≤ 3/4 * mass (wt s h) D := by
  have hw := wt_summable hs hh
  have hn := wt_nonneg s hh
  apply (hw.indicator E).tsum_le_of_sum_range_le
  intro L
  calc
    _ = ∑ n ∈ Finset.range L, ∑ p ∈ primeRange L, charge s h E n p :=
      Finset.sum_congr rfl (fun n hn => charge_eq s h he (Finset.mem_range.mp hn))
    _ = ∑ p ∈ primeRange L, ∑ n ∈ Finset.range L, charge s h E n p := Finset.sum_comm
    _ ≤ ∑ p ∈ primeRange L, ∑ x ∈ Finset.range L, charge s h E (p*x) p :=
      Finset.sum_le_sum (fun p hp => charge_col s hh E L (Finset.mem_filter.mp hp).2)
    _ = ∑ x ∈ Finset.range L, ∑ p ∈ primeRange L, charge s h E (p*x) p := Finset.sum_comm
    _ ≤ ∑ x ∈ Finset.range L, 3/4 * D.indicator (wt s h) x := by
      apply Finset.sum_le_sum
      intro x _
      by_cases e : x ∈ D
      · rw [indicator_of_mem e]
        exact child_total hs hh (hd x e).1 (hd x e).2 L
      rw [indicator_of_notMem e, mul_zero]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro p hp
      have z : p*x ∉ E := fun hx => e (he' p x (Finset.mem_filter.mp hp).2 hx)
      simp [charge, z]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hw.indicator D).sum_le_tsum _
        (fun i _ => indicator_nonneg (fun n _ => hn n) i)) (by norm_num)

theorem bounded_ideal (hs : 1 < s) (hh : 0 ≤ h) (hi : IdealOK I) (ho : Optimal (wt s h) I) :
    ∃ N : ℕ, ∀ x ∈ I, rank x < N := by
  obtain ⟨M,hM⟩ := exists_nat_gt (4*zetaBudget s)
  let N := M+1
  let D := {x : ℕ | x ∈ I ∧ N ≤ rank x}
  let E := parents I \ parents (I \ D)
  have hd : ∀ x ∈ D, 2 ≤ x ∧ 4 * zetaBudget s ≤ rank x := by
    intro x hx
    have xe : x ≠ 0 := fun e => hi.1 (e ▸ hx.1)
    have hr : M+1 ≤ rank x := hx.2
    have xo : x ≠ 1 := by
      intro e
      simp [e, rank] at hr
    exact ⟨by omega, hM.le.trans (by exact_mod_cast (show M ≤ rank x by omega))⟩
  have hok : IdealOK (I \ D) := by
    refine ⟨fun e => hi.1 e.1, ⟨hi.2.1, by simp [D, N, rank]⟩, ?_⟩
    intro n d hn dvd
    refine ⟨hi.2.2 hn.1 dvd,fun de => hn.2 ⟨hn.1,?_⟩⟩
    obtain ⟨k,rfl⟩ := dvd
    have nn : d*k ≠ 0 := fun e => hi.1 (e ▸ hn.1)
    rw [Last.rank_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)]
    exact de.2.trans (Nat.le_add_right _ _)
  have he : ∀ n ∈ E, n ≠ 0 ∧ N < rank n := by
    intro n en
    refine ⟨en.1.1,?_⟩
    by_contra! e
    apply en.2
    refine ⟨en.1.1,?_⟩
    intro p d hp eq
    refine ⟨en.1.2 p d hp eq, fun hd' => ?_⟩
    have dn : d ≠ 0 := right_ne_zero_of_mul (eq ▸ en.1.1)
    rw [eq, Last.rank_prime hp dn] at e
    have := hd'.2
    omega
  have he' : ∀ p x : ℕ, p.Prime → p*x ∈ E → x ∈ D := by
    intro p x hp e
    obtain ⟨hn,hr⟩ := he _ e
    rw [Last.rank_prime hp (right_ne_zero_of_mul hn)] at hr
    exact ⟨e.1.2 p x hp rfl, Nat.le_of_lt_succ hr⟩
  have ht := loss_bound hs hh hd (fun n e =>
    ⟨(he n e).1,(Nat.zero_le N).trans_lt (he n e).2⟩) he'
  have hw := wt_summable hs hh
  have hn := wt_nonneg s hh
  have hcost := opt_remove hw hn ho (show D ⊆ I from fun _ h => h.1) hok (Subset.refl E)
  refine ⟨N, fun x hx => ?_⟩
  by_contra! high
  have xe : x ∈ D := ⟨hx,high⟩
  have pos : 0 < mass (wt s h) D :=
    (hw.indicator D).tsum_pos (indicator_nonneg (fun i _ => hn i)) x
      (by rw [indicator_of_mem xe]; exact wt_pos s hh (hd x xe).1)
  linarith
end Whole.Rank
end ModuleBounded

/-! ## Classification -/
section ModuleClassification
/-! The reduction of the unrestricted problem to two rough-layer comparisons. -/
namespace Whole
variable {A : Set ℕ} {s h : ℝ}

theorem layer_primitive {j : ℕ} (hj : 1 ≤ j) : Primitive (layer j) := by
  constructor
  · intro n hn
    have h0 := hn.1
    have h1 : n ≠ 1 := by
      intro e
      have := hn.2
      simp [e, rank] at this
      omega
    omega
  intro m hm n hn hmn
  obtain ⟨d,rfl⟩ := hmn
  have hd := right_ne_zero_of_mul hn.1
  have hr := hn.2
  rw [Last.rank_mul hm.1 hd, hm.2] at hr
  have ho := Last.one_of_rank (x := d) ⟨hd, by omega⟩
  simp [ho]

def Comparison (s : ℝ) : Prop :=
  ∀ r m ℓ k : ℕ, ∀ y : ℝ, r.Prime → m.Prime → r < m →
    (∀ p : ℕ, p.Prime → r < p → m ≤ p) → ℓ + 1 < k → 0 ≤ y →
    U m (ℓ+1) s y ≤ U m k s y → U m ℓ s (y+Real.log r) < U m (k-1) s (y+Real.log r)

theorem dichotomy (hs : 1 < s) (hh : 0 ≤ h) (ha : Wins (wt s h) A) :
    (∃ j, 1 ≤ j ∧ A = layer j) ∨
      ∃ r m ℓ k : ℕ, ∃ y : ℝ, r.Prime ∧ m.Prime ∧ r < m ∧
        (∀ p : ℕ, p.Prime → r < p → m ≤ p) ∧ ℓ + 1 < k ∧ 0 ≤ y ∧
        U m (ℓ+1) s y ≤ U m k s y ∧ U m (k-1) s (y+Real.log r) ≤ U m ℓ s (y+Real.log r) := by
  obtain ⟨hi,ho,sh,eq⟩ := winning_ideal hs hh ha
  simpa only [eq] using whole_or_forbidden hs hh (wt_summable hs hh) (wt_nonneg s hh)
    hi ho sh (Rank.bounded_ideal hs hh hi ho)

theorem whole_of_comparison (hs : 1 < s) (hh : 0 ≤ h) (hc : Comparison s)
    (ha : Wins (wt s h) A) : ∃ j, 1 ≤ j ∧ A = layer j := by
  rcases dichotomy hs hh ha with hw|⟨r,m,ℓ,k,y,hr,hm,hrm,nxt,hl,hy,hf,hg⟩
  · exact hw
  exact False.elim ((hc r m ℓ k y hr hm hrm nxt hl hy hf).not_ge hg)

theorem attained (hs : 1 < s) (hh : 0 ≤ h) : ∃ A, Wins (wt s h) A :=
  exists_winner (wt_summable hs hh) (wt_nonneg s hh)

theorem classification (hs : 1 < s) (hh : 0 ≤ h) (hc : Comparison s) :
    (∃ j, 1 ≤ j ∧ Wins (wt s h) (layer j)) ∧
    (∀ B, Wins (wt s h) B ↔ ∃ j, 1 ≤ j ∧ B = layer j ∧
      ∀ k, 1 ≤ k → mass (wt s h) (layer k) ≤ mass (wt s h) (layer j)) := by
  obtain ⟨A,hA⟩ := attained hs hh
  obtain ⟨j,hj,rfl⟩ := whole_of_comparison hs hh hc hA
  refine ⟨⟨j,hj,hA⟩,fun B => ⟨fun hb => ?_,?_⟩⟩
  · obtain ⟨k,hk,rfl⟩ := whole_of_comparison hs hh hc hb
    exact ⟨k,hk,rfl,fun i hi => hb.2 _ (layer_primitive hi)⟩
  rintro ⟨k,hk,rfl,he⟩
  exact ⟨layer_primitive hk, fun C hC => (hA.2 C hC).trans (he j hj)⟩

end Whole
end ModuleClassification

/-! ## Cutoff -/
section ModuleCutoff
open Set Filter Topology
namespace Whole
variable {m j k : ℕ} {s h : ℝ}

/-- First positive rank with a nonincreasing next pure-power mass. -/
def Cut (s : ℝ) (j : ℕ) : Prop := 1 ≤ j ∧ P 2 s (j+1) ≤ P 2 s j

theorem cut_exists (hs : 1 < s) : ∃ j, Cut s j := by
  by_contra! bad
  have he (i : ℕ) : P 2 s 1 ≤ P 2 s (i+1) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact ih.trans (le_of_not_ge (fun h => bad _ ⟨Nat.succ_pos _,h⟩))
  have ht := (P_summable (m := 2) hs).tendsto_atTop_zero
  have ev : ∀ᶠ i in atTop, P 2 s i < P 2 s 1 := ht.eventually (gt_mem_nhds (P_pos hs _))
  obtain ⟨i,hi,hl⟩ := (ev.and (eventually_ge_atTop 1)).exists
  cases i with
  | zero => omega
  | succ i => exact hi.not_ge (he i)

open Classical in
def J (s : ℝ) (hs : 1 < s) : ℕ := Nat.find (cut_exists hs)

theorem first_cut (hs : 1 < s) : IsLeast {j | Cut s j} (J s hs) := by
  classical
  exact ⟨Nat.find_spec (cut_exists hs), fun _ hj => Nat.find_min' (cut_exists hs) hj⟩

lemma all_rough (j : ℕ) : rough 2 j = layer j := by
  ext n
  exact ⟨fun h => h.1,fun hn => ⟨hn,fun _ hp _ => hp.two_le⟩⟩

theorem strict_descent (hs : 1 < s) (hh : 0 ≤ h) (hi : J s hs ≤ j) :
    mass (wt s h) (layer (j+1)) < mass (wt s h) (layer j) := by
  have hcut : Cut s (J s hs) := (first_cut hs).1
  have hj := hcut.1.trans hi
  have hd := (pure_strict Nat.prime_two hs).antitone hi
  have hle := (div_le_one (P_pos hs j)).mp
    (hd.trans ((div_le_one (P_pos hs _)).mpr hcut.2))
  have hz := strict_later Nat.prime_two (g := 1) (j := j) (by decide)
    hs hh (Or.inr hj) (by rw [Nat.add_comm]; exact hle)
  simpa only [U, all_rough, Nat.add_comm 1] using hz

def Main (s h : ℝ) (hs : 1 < s) : Prop :=
  (∃ j, 1 ≤ j ∧ j ≤ J s hs ∧ Wins (wt s h) (layer j)) ∧
  ∀ A, Wins (wt s h) A ↔
    ∃ j, 1 ≤ j ∧ j ≤ J s hs ∧ A = layer j ∧
      ∀ k, 1 ≤ k → k ≤ J s hs → mass (wt s h) (layer k) ≤ mass (wt s h) (layer j)

theorem main_of_comparison (hs : 1 < s) (hh : 0 ≤ h) (hc : Comparison s) : Main s h hs := by
  have limit (i : ℕ) (hw : Wins (wt s h) (layer i)) : i ≤ J s hs := by
    by_contra! hlt
    obtain _|j := i
    · omega
    have h1 : 1 ≤ J s hs := (show Cut s (J s hs) from (first_cut hs).1).1
    exact (strict_descent hs hh (show J s hs ≤ j by omega)).not_ge
      (hw.2 _ (layer_primitive (by omega)))
  obtain ⟨⟨j,hj,hw⟩,hclass⟩ := classification hs hh hc
  refine ⟨⟨j,hj,limit _ hw,hw⟩,fun A => ⟨fun ha => ?_,?_⟩⟩
  · obtain ⟨k,hk,rfl,hm⟩ := (hclass A).mp ha
    exact ⟨k,hk,limit _ ha,rfl,fun i hi _ => hm i hi⟩
  rintro ⟨k,hk,_,rfl,he⟩
  exact ⟨layer_primitive hk, fun B hB => (hw.2 B hB).trans (he j hj (limit _ hw))⟩
end Whole
end ModuleCutoff

/-! ## Transfer -/
section ModuleTransfer
/-! Lemma 4 with the actual integer sums, including the exponent-one endpoint. -/
namespace Whole
open Transport
variable {m r ℓ k g : ℕ} {s h h₀ : ℝ}

lemma transfer_gap (hr : r.Prime) (hm : m.Prime) (hrm : r < m) (hg : 0 < g)
    (hpos : 0 < h₀)
    (h1 : U m (g+(ℓ+1)) 1 h₀ < U m (ℓ+1) 1 h₀)
    (h2 : U m ℓ 1 (h₀+Real.log r) < U m (g+ℓ) 1 (h₀+Real.log r))
    (hs : 1 ≤ s) (hh : 0 ≤ h)
    (h3 : U m (ℓ+1) s h ≤ U m (g+(ℓ+1)) s h) :
    U m ℓ s (h+Real.log r) < U m (g+ℓ) s (h+Real.log r) := by
  have hb := log_prime hr
  have hbm : Real.log r < Real.log m := Real.log_lt_log
    (Nat.cast_pos.mpr hr.pos) (Nat.cast_lt.mpr hrm)
  obtain ⟨a,ha,hra⟩ := pure_root hm hg (ℓ+1)
  obtain ⟨z,hz,hrz⟩ := pure_root hm hg ℓ
  have hd := transport (X := X m) (h₀ := h₀) hg ℓ (fun _ ht => pure_euler hm ht)
    (log_prime hm) hbm (fun _ ht => P_pos ht) ha hra hz hrz (pure_strict hm hz)
    ((baseSum m).regular hm g le_rfl (Or.inr (Nat.succ_pos ℓ)))
    ((baseSum m).regular hm g hb.le (Or.inl hb))
    hpos (by
      rw [(baseSum m).lap_diff hm g le_rfl hpos.le (Or.inl hpos),sub_neg]
      exact h1) (by
      rw [(baseSum m).lap_diff hm g le_rfl (add_pos hpos hb).le (Or.inl (add_pos hpos hb)),sub_pos]
      exact h2) hs hh (by
      rw [(baseSum m).lap_diff hm g hs hh (Or.inr (Nat.succ_pos ℓ)),sub_nonneg]
      exact h3)
  rw [(baseSum m).lap_diff hm g hs (add_nonneg hh hb.le)
    (Or.inl (add_pos_of_nonneg_of_pos hh hb)),sub_pos] at hd
  exact hd

theorem lemma_four (hr : r.Prime) (hm : m.Prime) (hrm : r < m) (hk : ℓ+1 < k)
    (hpos : 0 < h₀)
    (h1 : U m k 1 h₀ < U m (ℓ+1) 1 h₀)
    (h2 : U m ℓ 1 (h₀+Real.log r) < U m (k-1) 1 (h₀+Real.log r))
    (hs : 1 ≤ s) (hh : 0 ≤ h)
    (h3 : U m (ℓ+1) s h ≤ U m k s h) :
    U m ℓ s (h+Real.log r) < U m (k-1) s (h+Real.log r) := by
  let g := k - (ℓ+1)
  have hg : 0 < g := by unfold g; omega
  have he : g + (ℓ+1) = k := by unfold g; omega
  have he' : g + ℓ = k-1 := by omega
  rw [← he'] at h2 ⊢
  rw [← he] at h1 h3
  exact transfer_gap hr hm hrm hg hpos h1 h2 hs hh h3

def Brackets : Prop := ∀ r m ℓ : ℕ, r.Prime → m.Prime → r < m →
  (∀ p : ℕ, p.Prime → r < p → m ≤ p) →
  ∃ L H : ℝ, 0 < L ∧ L < H ∧ H < L + Real.log r ∧
    ∀ k : ℕ, ℓ+1 < k → U m k 1 L < U m (ℓ+1) 1 L ∧ U m ℓ 1 H < U m (k-1) 1 H

theorem comparison_of_brackets (hs : 1 ≤ s) (hb : Brackets) : Comparison s := by
  intro r m ℓ k y hr hm hrm prev hk hy hu
  obtain ⟨L,H,hL,hH,hwidth,h⟩ := hb r m ℓ hr hm hrm prev
  obtain ⟨ha,hb'⟩ := h k hk
  apply lemma_four hr hm hrm hk hL ha _ hs hy hu
  let g := k-(ℓ+1)
  have he : g+ℓ = k-1 := by unfold g; omega
  rw [← he] at hb' ⊢
  exact shift_sign hm (show 0 < g by omega) le_rfl (hL.trans hH) hwidth hb'.le

end Whole
end ModuleTransfer

/-! ## LargeKernel -/
section ModuleLargeKernel
/-! The scalar kernels in Lemma 5, with logarithms and shifts divided by log m. -/
open Real Set
namespace Whole.Large

def b : ℝ := 1.465
def c (j : ℕ) : ℝ := if j = 0 then 0.104 else 0.209
def K : ℝ := 2.32
def avg (x h : ℝ) : ℝ := log (1+h/x) / h
def mom (x h : ℝ) : ℝ := 1 / (x*(x+h))
def slope (x h : ℝ) : ℝ := mom x h * (1/x + 1/(x+h))

theorem b_pos : 0 < b := by norm_num [b]
theorem K_pos : 0 < K := by norm_num [K]

private theorem pos_of_deriv {f g : ℝ → ℝ} (hf : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (g x) x)
    (hp : ∀ x : ℝ, 0 < x → 0 < g x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have h : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun y hy =>
      (hd _ hy).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro y hy
    rw [(hd y (le_of_lt hy)).deriv]
    exact hp y hy
  simpa [hf] using h (self_mem_Ici) (mem_Ici.mpr hx.le) hx

theorem log_lower {x : ℝ} (hx : 0 < x) :
    2*x/(2+x) < log (1+x) := by
  apply sub_pos.mp
  refine pos_of_deriv (f := fun t => log (1+t) - 2*t/(2+t))
    (g := fun t => t^2/((1+t)*(2+t)^2)) (by norm_num) ?_ (by intros; positivity) hx
  intro t ht
  have h := hasDerivAt_id' t
  refine (((h.const_add 1).log (by dsimp; positivity)).sub
    ((h.const_mul 2).div (h.const_add 2) (by dsimp; positivity))).congr_deriv ?_
  dsimp
  field_simp
  ring

theorem log_upper {x : ℝ} (hx : 0 < x) :
    log (1+x) < 2*x/(2+x)+x^3/(6*(1+x)*(2+x)) := by
  apply sub_pos.mp
  refine pos_of_deriv (f := fun t => 2*t/(2+t)+t^3/(6*(1+t)*(2+t))-log (1+t))
    (g := fun t => t^4/(6*(1+t)^2*(2+t)^2)) (by norm_num) ?_ (by intros; positivity) hx
  intro t ht
  have h := hasDerivAt_id' t
  have hu := (h.const_mul 2).div (h.const_add 2) (by dsimp; positivity)
  have hv := (h.pow 3).div (((h.const_add 1).const_mul 6).mul (h.const_add 2))
    (by dsimp; positivity)
  refine ((hu.add hv).sub ((h.const_add 1).log (by dsimp; positivity))).congr_deriv ?_
  dsimp
  field_simp
  ring

theorem avg_lower {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    1/(x+h/2) < avg x h := by
  unfold avg
  apply (lt_div_iff₀ hh).2
  refine lt_of_eq_of_lt ?_ (log_lower (div_pos hh hx))
  field_simp

theorem avg_upper {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    avg x h < 1/(x+h/2) + h^2/(12*(x+h/2)*(x*(x+h))) := by
  unfold avg
  apply (div_lt_iff₀ hh).2
  refine lt_of_lt_of_eq (log_upper (div_pos hh hx)) ?_
  field_simp
  ring

theorem gap {x : ℝ} {j : ℕ} (hx : 0 ≤ x)
    (hs : x = 0 ∧ j = 0 ∨ 1 ≤ x ∧ j ≠ 0) :
    0 < (1-b/2)*((x+1)*(x+1+b)) -
       (b^2/12+c j*(x+1+b/2))*(x+b) := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨hx', hj⟩
  · norm_num [b,c]
  · norm_num [b,c,hj]
    nlinarith [sq_nonneg (x-1)]

theorem lower_shift {x : ℝ} {j : ℕ} (hx : 0 ≤ x)
    (hs : x = 0 ∧ j = 0 ∨ 1 ≤ x ∧ j ≠ 0) :
    avg (x+1) b + c j*mom (x+1) b < 1/(x+b) := by
  have hb := b_pos
  apply lt_trans (add_lt_add_left (avg_upper (x := x+1) (by positivity) hb) _)
  unfold mom
  have hg := gap hx hs
  field_simp
  linarith only [hg]

theorem upper_shift {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    1/(x+2*(1+δ)) < avg (x+(1+δ)) (2*(1+δ)) := by
  have h := avg_lower (x := x+(1+δ)) (h := 2*(1+δ)) (by positivity) (by positivity)
  convert h using 2
  ring_nf


theorem mom_pos {x h : ℝ} (hx : 0 < x) (hh : 0 < h) : 0 < mom x h := by
  unfold mom; positivity

theorem slope_pos {x h : ℝ} (hx : 0 < x) (hh : 0 < h) : 0 < slope x h := by
  unfold slope mom; positivity

theorem mom_anti {x y h : ℝ} (hx : 0 < x) (hh : 0 < h) (hxy : x ≤ y) :
    mom y h ≤ mom x h := by
  unfold mom
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hxy (by linarith) (by positivity) (by linarith))

theorem slope_anti {x y h : ℝ} (hx : 0 < x) (hh : 0 < h) (hxy : x ≤ y) :
    slope y h ≤ slope x h := by
  have hy := hx.trans_le hxy
  unfold slope
  exact mul_le_mul (mom_anti hx hh hxy)
    (add_le_add (one_div_le_one_div_of_le hx hxy)
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
    (by positivity) (mom_pos hx hh).le

theorem slope_bound {x L h : ℝ} (hx : 0 ≤ x) (hL : 0 < L) (hh : 0 < h) :
    x*slope (x+L) h ≤ 2*mom (x+L) h := by
  unfold slope
  rw [mul_comm x, mul_assoc, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (mom_pos (by positivity) hh).le
  rw [add_mul, one_div, one_div, inv_mul_eq_div, inv_mul_eq_div]
  have h1 : x/(x+L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2 : x/(x+L+h) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

theorem mom_step {x h δ : ℝ} (hx : 2 ≤ x) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hd : δ ≤ 0.15) :
    2 * mom x h ≤ K * mom (x+δ) h := by
  have hx' : 0 < x := by linarith
  have hs : (x+δ)*(x+δ+h) ≤ (1.075*x)*(1.075*(x+h)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hp : 0 ≤ x*(x+h) := by positivity
  unfold mom K
  field_simp
  linarith only [hs,hp]

theorem avg_deriv {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    HasDerivAt (fun z => avg z h) (-mom x h) x := by
  have h1 := (hasDerivAt_const x h).div (hasDerivAt_id' x) hx.ne'
  have h2 := (h1.const_add 1).log (by dsimp; positivity)
  refine (h2.div_const h).congr_deriv ?_
  dsimp [mom]
  field_simp
  ring

theorem mom_deriv {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    HasDerivAt (fun z => mom z h) (-slope x h) x := by
  have h1 := hasDerivAt_id' x
  have h2 := h1.mul (h1.add_const h)
  refine ((hasDerivAt_const x (1 : ℝ)).div h2 (by dsimp; positivity)).congr_deriv ?_
  dsimp [slope,mom]
  field_simp
  ring

end Whole.Large
end ModuleLargeKernel

/-! ## LargeAbel -/
section ModuleLargeAbel
/-! Summation by parts for the prime measures of Lemma 5.
We use the integrated reciprocal kernels, avoiding interchanging two integrals. -/
open Real Set Filter
namespace Whole.Large

/-- Cumulative mass of the atoms strictly before index n. -/
def cum (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, w i

theorem cum_succ (w : ℕ → ℝ) (n : ℕ) : cum w (n+1) = cum w n + w n :=
  Finset.sum_range_succ w n

/-- The left and right inequalities in the prime discrepancy bound,
sampled just before and just after each atom. -/
structure Disc (q w : ℕ → ℝ) (δ : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  support : ∀ i, 0 < w i → 1 ≤ q i
  lower : ∀ i, 0 < w i → q i ≤ 1+δ+cum w i
  upper : ∀ i, 0 < w i → 1+cum w (i+1)-0.104 ≤ q i
  unbounded : ∀ t : ℝ, ∃ N, t ≤ cum w N

/-- A decreasing nonnegative kernel f and its tail integral F. -/
structure Tail (F f : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 < t → 0 ≤ f t
  anti : ∀ {u v}, 0 < u → u ≤ v → f v ≤ f u
  deriv : ∀ t, 0 < t → HasDerivAt F (-f t) t
  lower : ∀ t, 0 < t → 0 ≤ F t
  upper : ∀ t, 1 ≤ t → F t ≤ 1/t

theorem avg_tail {h : ℝ} (hh : 0 < h) :
    Tail (fun x => avg x h) (fun x => mom x h) where
  nonneg _ hx := (mom_pos hx hh).le
  anti hx hxy := mom_anti hx hh hxy
  deriv _ hx := avg_deriv hx hh
  lower _ hx := le_trans (by positivity) (avg_lower hx hh).le
  upper x hx := by
    have hx' : 0 < x := by linarith
    unfold avg
    rw [div_le_iff₀ hh]
    have H := Real.log_le_sub_one_of_pos (x := 1+h/x) (by positivity)
    rw [div_mul_eq_mul_div, one_mul]; linarith

theorem mom_tail {h : ℝ} (hh : 0 < h) :
    Tail (fun x => mom x h) (fun x => slope x h) where
  nonneg _ hx := (slope_pos hx hh).le
  anti hx hxy := slope_anti hx hh hxy
  deriv _ hx := mom_deriv hx hh
  lower _ hx := (mom_pos hx hh).le
  upper x hx := by
    have hx' : 0 < x := by linarith
    exact one_div_le_one_div_of_le hx' (le_mul_of_one_le_right hx'.le (by linarith))

variable {q w : ℕ → ℝ} {δ z : ℝ} {F f : ℝ → ℝ}

theorem Tail.step (H : Tail F f) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    (y-x)*f y ≤ F x-F y ∧ F x-F y ≤ (y-x)*f x := by
  rcases hy.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (fun a => -f a) hlt
    (fun a ha => (H.deriv a (hx.trans_le ha.1)).continuousAt.continuousWithinAt)
    (fun a ha => H.deriv a (hx.trans ha.1))
  have hyx := sub_pos.mpr hlt
  have he' : F x-F y = (y-x)*f t := by linarith [(eq_div_iff hyx.ne').mp he]
  rw [he']
  exact ⟨mul_le_mul_of_nonneg_left (H.anti (hx.trans ht.1) ht.2.le) hyx.le,
    mul_le_mul_of_nonneg_left (H.anti hx ht.1.le) hyx.le⟩

/-- Lower Riemann comparison from the discrepancy before an atom. -/
theorem Disc.lower_sum (H : Disc q w δ) (D : Tail F f) (hz : 0 ≤ z) (hd : 0 ≤ δ)
    (hs : Summable (fun i => w i * f (z+q i))) :
    F (z+(1+δ)) ≤ ∑' i, w i * f (z+q i) := by
  have partSum (N : ℕ) :
      F (z+(1+δ)) - F (z+(1+δ)+cum w N) ≤ ∑ i ∈ Finset.range N, w i * f (z+q i) := by
    induction N with
    | zero => simp [cum]
    | succ n ih =>
      rw [Finset.sum_range_succ,cum_succ]
      rcases (H.nonneg n).eq_or_lt with hn|hn
      · simpa [← hn] using ih
      have hp : 0 < z+q n := by linarith [H.support n hn]
      have hq : z+q n ≤ z+(1+δ)+cum w n := by linarith [H.lower n hn]
      have h1 := (D.step (hp.trans_le hq)
        (y := z+(1+δ)+(cum w n+w n)) (by linarith)).2
      have h2 := mul_le_mul_of_nonneg_left (D.anti hp hq) hn.le
      linarith
  have hnn (i : ℕ) : 0 ≤ w i * f (z+q i) := by
    rcases (H.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    exact mul_nonneg hi.le (D.nonneg _ (by linarith [H.support i hi]))
  by_contra! hc
  set ε := F (z+(1+δ)) - ∑' i, w i * f (z+q i)
  have he : 0 < ε := sub_pos.mpr hc
  obtain ⟨N,hN⟩ := H.unbounded (1/ε)
  have hN' : 1/ε < z+(1+δ)+cum w N := by linarith
  have hs' := hs.sum_le_tsum (Finset.range N) (fun i _ => hnn i)
  have h1 := D.upper (z+(1+δ)+cum w N) (by linarith [show 0 < 1/ε by positivity])
  have h2 : 1/(z+(1+δ)+cum w N) < ε := (one_div_lt he (by linarith [show 0 < 1/ε by positivity])).mp hN'
  dsimp [ε] at h2
  linarith [partSum N]

private def clipped (F f : ℝ → ℝ) (z s : ℝ) :=
  F (z+1+max (s-0.104) 0) + max (0.104-s) 0 * f (z+1)

private theorem clip_bound (D : Tail F f) (hz : 0 ≤ z) {u v r : ℝ}
    (hu : u ≤ v) (hr : 1 ≤ r) (hr' : 1+v-0.104 ≤ r) :
    (v-u)*f (z+r) ≤ clipped F f z u - clipped F f z v := by
  let a := max (u-0.104) 0
  let b' := max (v-0.104) 0
  let c := max (0.104-u) 0
  let d := max (0.104-v) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hab : a ≤ b' := max_le_max (by linarith) le_rfl
  have hb : 1+b' ≤ r := by
    have h : b' ≤ r-1 := max_le (by linarith) (by linarith)
    linarith
  have hcd : d ≤ c := max_le_max (by linarith) le_rfl
  have hid : v-u = (b'-a)+(c-d) := by
    dsimp [a,b',c,d]
    simp only [max_def]
    split_ifs <;> linarith
  have h₁ := (D.step (x := z+1+a) (y := z+1+b') (by linarith) (by linarith)).1
  have h₂ := mul_le_mul_of_nonneg_left
    (D.anti (u := z+1+b') (v := z+r) (by linarith) (by linarith)) (sub_nonneg.mpr hab)
  have h₃ := mul_le_mul_of_nonneg_left
    (D.anti (u := z+1) (v := z+r) (by linarith) (by linarith)) (sub_nonneg.mpr hcd)
  rw [hid]
  change _ ≤ F (z+1+a)+c*f (z+1) - (F (z+1+b')+d*f (z+1))
  linarith only [h₁,h₂,h₃]

theorem Disc.upper_sum (H : Disc q w δ) (D : Tail F f) (hz : 0 ≤ z) :
    Summable (fun i => w i * f (z+q i)) ∧
    (∑' i, w i * f (z+q i)) ≤ F (z+1) + 0.104*f (z+1) := by
  have partSum (N : ℕ) :
      (∑ i ∈ Finset.range N, w i * f (z+q i)) ≤ clipped F f z 0 - clipped F f z (cum w N) := by
    induction N with
    | zero => simp [cum]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      rcases (H.nonneg n).eq_or_lt with hn|hn
      · rw [cum_succ, ← hn]
        simpa using ih
      have hb := clip_bound D hz (u := cum w n) (v := cum w (n+1))
        (by rw [cum_succ]; linarith) (H.support n hn) (H.upper n hn)
      rw [cum_succ,add_sub_cancel_left] at hb
      rw [cum_succ]
      linarith only [hb,ih]
  have hnn (i : ℕ) : 0 ≤ w i * f (z+q i) := by
    rcases (H.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    exact mul_nonneg hi.le (D.nonneg _ (by linarith [H.support i hi]))
  have bound (N : ℕ) :
      (∑ i ∈ Finset.range N, w i * f (z+q i)) ≤ F (z+1)+0.104*f (z+1) := by
    have hc : 0 ≤ clipped F f z (cum w N) :=
      add_nonneg (D.lower _ (by linarith [le_max_right (cum w N - 0.104) 0]))
        (mul_nonneg (le_max_right _ _) (D.nonneg _ (by linarith)))
    have h0 : clipped F f z 0 = F (z+1)+0.104*f (z+1) := by norm_num [clipped,max_def]
    rw [← h0]
    exact (partSum N).trans (sub_le_self _ hc)
  have hs := summable_of_sum_range_le hnn bound
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall bound)⟩

end Whole.Large
end ModuleLargeAbel

/-! ## LargeRank -/
section ModuleLargeRank
/-! Rank sums and the recurrence obtained by marking a prime-power divisor.
All logarithmic lengths are in units of log m. -/
open Real Set
namespace Whole.Large

def X (m n : ℕ) : ℝ := log n / log m
def atom (m i p : ℕ) : ℝ :=
  if p.Prime ∧ m ≤ p then X m p / (p : ℝ)^(i+1) else 0
def coeff (m i : ℕ) : ℝ := ∑' p, atom m i p
def conv (m i : ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑' p, atom m i p * f (z+((i:ℝ)+1)*X m p)
def term (m j : ℕ) (f : ℝ → ℝ) (n : rough m j) : ℝ := f (X m n.val) / n.val
def Good (m j : ℕ) (f : ℝ → ℝ) : Prop := Summable (term m j f)
def L (m j : ℕ) (f : ℝ → ℝ) : ℝ := ∑' n, term m j f n
def recip (a x : ℝ) := 1/(x+a)
def mkMom (t h x : ℝ) := mom (x+t) h
def J (m j : ℕ) (t h : ℝ) := L m j (mkMom t h)
def mark (f : ℝ → ℝ) (x : ℝ) := x*f x

/-- Mark a prime power of exponent i+1, then sum over the complementary factor.
The complementary factor has rank j-i. -/
def Renewal (m : ℕ) : Prop :=
  ∀ (j : ℕ) (f : ℝ → ℝ), (∀ x, 0 ≤ x → 0 ≤ f x) → Good m (j+1) (mark f) →
  (∀ i ≤ j, Good m (j-i) (conv m i f)) ∧
  L m (j+1) (mark f) = ∑ i ∈ Finset.range (j+1), L m (j-i) (conv m i f)

/-- Normalized version of the repeated-prime bound. -/
structure Repeats (m : ℕ) : Prop where
  summable : ∀ i, Summable (atom m (i+1))
  total : ∀ j, (∑ i ∈ Finset.range j, coeff m (i+1)*K^(i+1)) ≤ 0.105

variable {m j : ℕ} {f g : ℝ → ℝ} {h t : ℝ}

theorem X_nonneg (m n : ℕ) : 0 ≤ X m n := by
  have h (k : ℕ) : 0 ≤ log k := by
    cases k with
    | zero => simp
    | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
  exact div_nonneg (h n) (h m)

theorem log_pos_of_prime (hm : m.Prime) : 0 < log m :=
  Real.log_pos (by exact_mod_cast hm.one_lt)

theorem X_ge_one (hm : m.Prime) {p : ℕ} (hp : m ≤ p) : 1 ≤ X m p := by
  apply (one_le_div (log_pos_of_prime hm)).mpr
  exact Real.log_le_log (by exact_mod_cast hm.pos) (by exact_mod_cast hp)

theorem X_cases (hm : m.Prime) (n : rough m j) :
    X m n = 0 ∧ j = 0 ∨ 1 ≤ X m n ∧ j ≠ 0 := by
  have nr := n.property.1.2
  by_cases ho : n.val = 1
  · left
    rw [ho] at nr
    simp [rank] at nr
    simp [X, ho, ← nr]
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd ho
  refine Or.inr ⟨X_ge_one hm ((n.property.2 p hp hpn).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero n.property.1.1) hpn)),?_⟩
  intro hj
  have nr0 := nr.trans hj
  exact (Nat.primeFactorsList_eq_nil _ |>.mp (List.length_eq_zero_iff.mp nr0)).elim
    n.property.1.1 ho

theorem rough_witness (hm : m.Prime) (j : ℕ) : m^j ∈ rough m j := by
  refine ⟨⟨pow_ne_zero j hm.ne_zero, by simp [rank,hm.primeFactorsList_pow]⟩,?_⟩
  intro p hp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp hm).mp (hp.dvd_of_dvd_pow hd)).symm.le

theorem U_scale (hm : m.Prime) (j : ℕ) (a : ℝ) :
    L m j (recip a) = log m * U m j 1 (a * log m) := by
  unfold U mass L
  rw [← tsum_subtype, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hM := (log_pos_of_prime hm).ne'
  unfold term recip X wt
  rw [Real.rpow_neg_one]
  have e : log n.val / log m + a = (a * log m + log n.val) / log m := by field_simp; ring
  rw [e,div_div_eq_mul_div]
  ring

theorem term_nonneg (m j : ℕ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (n : rough m j) :
    0 ≤ term m j f n := div_nonneg (hf _ (X_nonneg _ _)) (Nat.cast_nonneg _)

theorem L_nonneg (m j : ℕ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    0 ≤ L m j f := tsum_nonneg (term_nonneg m j hf)

theorem L_le (hf : Good m j f) (hg : Good m j g)
    (h : ∀ x, 0 ≤ x → f x ≤ g x) : L m j f ≤ L m j g :=
  Summable.tsum_le_tsum (fun n => div_le_div_of_nonneg_right
    (h _ (X_nonneg m n.val)) (Nat.cast_nonneg _)) hf hg

theorem L_lt (hm : m.Prime) (hf : Good m j f) (hg : Good m j g)
    (h : ∀ x, 0 ≤ x → (x = 0 ∧ j = 0 ∨ 1 ≤ x ∧ j ≠ 0) → f x < g x) :
    L m j f < L m j g := by
  have h' (n : rough m j) : term m j f n < term m j g n :=
    div_lt_div_of_pos_right (h _ (X_nonneg _ _) (X_cases hm n))
      (by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1)
  exact Summable.tsum_lt_tsum (fun n => (h' n).le) (h' ⟨_,rough_witness hm j⟩) hf hg

theorem Good.of_dom (hg : Good m j g) (hf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (h : ∀ x, 0 ≤ x → f x ≤ g x) : Good m j f :=
  Summable.of_nonneg_of_le (term_nonneg _ _ hf)
    (fun n => div_le_div_of_nonneg_right (h _ (X_nonneg m n.val)) (Nat.cast_nonneg _)) hg

theorem Good.mul (hf : Good m j f) (a : ℝ) : Good m j (fun x => a*f x) := by
  unfold Good term at *
  simpa only [mul_div_assoc] using hf.mul_left a

theorem L_mul (m j : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    L m j (fun x => a*f x) = a*L m j f := by
  simp only [L,term,mul_div_assoc,tsum_mul_left]

theorem Good.add (hf : Good m j f) (hg : Good m j g) : Good m j (fun x => f x+g x) := by
  unfold Good term at *
  simpa only [add_div] using Summable.add hf hg

theorem L_add (hf : Good m j f) (hg : Good m j g) :
    L m j (fun x => f x+g x) = L m j f + L m j g := by
  simp only [L,term,add_div]
  exact Summable.tsum_add hf hg

theorem good_mom (hg : Good m j (recip t)) (ht : 1 ≤ t) (hh : 0 < h) :
    Good m j (mkMom t h) := by
  refine hg.of_dom (fun x hx => (mom_pos (by linarith) hh).le) ?_
  intro x hx
  have hp : 0 < x+t := by linarith
  exact one_div_le_one_div_of_le hp (le_mul_of_one_le_right hp.le (by linarith))

theorem atom_nonneg (m i p : ℕ) : 0 ≤ atom m i p := by
  unfold atom
  split
  · exact div_nonneg (X_nonneg _ _) (by positivity)
  · exact le_rfl

theorem conv_nonneg (m i : ℕ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ conv m i f x := by
  apply tsum_nonneg
  intro p
  have hp := X_nonneg m p
  exact mul_nonneg (atom_nonneg _ _ _) (hf _ (by positivity))

theorem Renewal.first (H : Renewal m) (hf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hg : Good m (j+1) (mark f)) :
    Good m j (conv m 0 f) ∧ L m j (conv m 0 f) ≤ L m (j+1) (mark f) := by
  obtain ⟨h₁,h₂⟩ := H j f hf hg
  refine ⟨h₁ 0 (Nat.zero_le _),?_⟩
  rw [h₂, Finset.sum_range_succ',Nat.sub_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => L_nonneg _ _ (conv_nonneg _ _ hf))

end Whole.Large
end ModuleLargeRank

/-! ## LargeCounting -/
section ModuleLargeCounting
/-! Counting each power of every prime divisor of a fixed integer. -/
open Real Set
namespace Whole.Large

def marked (m j i : ℕ) (f : ℝ → ℝ) (n : rough m (j+1)) (p : ℕ) : ℝ :=
  if p.Prime ∧ p^(i+1) ∣ n.val then X m p * f (X m n.val) / n.val else 0
def piece (m j i : ℕ) (f : ℝ → ℝ) (n : rough m (j+1)) :=
  ∑' p, marked m j i f n p

variable {m j i n p : ℕ} {f : ℝ → ℝ}

private theorem sum_divR (s : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) :
    (∑ n ∈ s, f n) / a = ∑ n ∈ s, f n / a := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem X_factorization (m : ℕ) (hn : n ≠ 0) :
    X m n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ)* X m p := by
  have he := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod,Nat.support_factorization] at he
  have hr : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) := by
    exact_mod_cast he.symm
  have hnn : ∀ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  unfold X
  rw [hr,Real.log_prod hnn,sum_divR]
  exact Finset.sum_congr rfl (fun p _ => by rw [Real.log_pow,mul_div_assoc])

theorem fac_le_rank (hn : n ≠ 0) (hp : p.Prime) :
    n.factorization p ≤ rank n := by
  let r := n.factorization p
  have hd : p^r ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  obtain ⟨a,ha⟩ := hd
  have han : a ≠ 0 := right_ne_zero_of_mul (show p^r*a ≠ 0 by rw [← ha]; exact hn)
  have h : rank n = r + rank a := by
    calc
      rank n = rank (p^r*a) := congrArg rank ha
      _ = _ := by rw [Last.rank_mul (pow_ne_zero _ hp.ne_zero) han, Last.rank_pow hp]
  change r ≤ rank n
  omega

theorem marked_support (n : rough m (j+1)) (i : ℕ) (f : ℝ → ℝ) (p : ℕ)
    (hp : p ∉ n.val.primeFactors) : marked m j i f n p = 0 := by
  unfold marked
  split
  · rename_i h
    exact False.elim (hp (Nat.mem_primeFactors.mpr ⟨h.1,
      dvd_trans (dvd_pow_self p (Nat.succ_ne_zero i)) h.2,n.property.1.1⟩))
  · rfl

theorem marked_nn (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (n : rough m (j+1)) (i p : ℕ) :
    0 ≤ marked m j i f n p := by
  unfold marked
  split
  · exact div_nonneg (mul_nonneg (X_nonneg _ _) (hf _ (X_nonneg _ _))) (Nat.cast_nonneg _)
  · exact le_rfl

theorem counting (n : rough m (j+1)) (f : ℝ → ℝ) :
    term m (j+1) (mark f) n = ∑ i ∈ Finset.range (j+1), piece m j i f n := by
  have hc (i : ℕ) : piece m j i f n =
      ∑ p ∈ n.val.primeFactors, marked m j i f n p :=
    tsum_eq_sum (marked_support n i f)
  simp_rw [hc]
  rw [Finset.sum_comm]
  unfold term mark
  rw [X_factorization m n.property.1.1,Finset.sum_mul,sum_divR]
  apply Finset.sum_congr rfl
  intro p hp'
  have hp := Nat.prime_of_mem_primeFactors hp'
  have hle := fac_le_rank n.property.1.1 hp
  rw [n.property.1.2] at hle
  rw [← Finset.sum_subset (Finset.range_mono hle) (f := fun i => marked m j i f n p)
    (by
      intro i _ h
      rw [Finset.mem_range] at h
      have hn : ¬p^(i+1) ∣ n.val := fun hd => h
        ((hp.pow_dvd_iff_le_factorization n.property.1.1).mp hd)
      simp [marked, hn])]
  have he : (∑ i ∈ Finset.range (n.val.factorization p), marked m j i f n p) =
      ∑ _i ∈ Finset.range (n.val.factorization p), X m p * f (X m n.val) / n.val := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact if_pos ⟨hp,(hp.pow_dvd_iff_le_factorization n.property.1.1).mpr
      (Finset.mem_range.mp hi)⟩
  rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← X_factorization m n.property.1.1]
  ring

end Whole.Large
end ModuleLargeCounting

/-! ## LargeRenewal -/
section ModuleLargeRenewal
/-! Reindex each marked divisor p^(i+1) by its complementary factor. -/
open Real Set
namespace Whole.Large

variable {m j i p : ℕ} {f : ℝ → ℝ}

def feed (m j i : ℕ) (f : ℝ → ℝ) (n : rough m (j-i)) (p : ℕ) : ℝ :=
  atom m i p * f (X m n.val+((i:ℝ)+1)*X m p) / n.val

theorem feed_nn (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (i : ℕ) (n : rough m (j-i)) (p : ℕ) :
    0 ≤ feed m j i f n p := by
  have h1 := X_nonneg m n.val
  have h2 := X_nonneg m p
  exact div_nonneg (mul_nonneg (atom_nonneg _ _ _) (hf _ (by positivity))) (Nat.cast_nonneg _)

theorem feed_sum (m j i : ℕ) (f : ℝ → ℝ) (n : rough m (j-i)) :
    (∑' p, feed m j i f n p) = term m (j-i) (conv m i f) n := by
  simp only [feed,term,conv,div_eq_mul_inv,tsum_mul_right]

private def embed (hi : i ≤ j) (hp : p.Prime) (hm : m ≤ p) (n : rough m (j-i)) :
    rough m (j+1) :=
  ⟨p^(i+1)*n.val, by
    have hn := n.property.1.1
    refine ⟨⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hn, ?_⟩,?_⟩
    · rw [Last.rank_mul (pow_ne_zero _ hp.ne_zero) hn, Last.rank_pow hp, n.property.1.2]
      omega
    intro q hq hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]
    exact n.property.2 q hq hd⟩

private theorem outside (hi : i ≤ j) (hp : p.Prime) (hm : m ≤ p)
    (n : rough m (j+1)) (hne : n ∉ Set.range (embed hi hp hm)) : marked m j i f n p = 0 := by
  unfold marked
  split
  · rename_i hd
    obtain ⟨d,hd'⟩ := hd.2
    have hn := n.property.1.1
    have hdn : d ≠ 0 := right_ne_zero_of_mul (show p^(i+1)*d ≠ 0 by rw [← hd']; exact hn)
    have hdg : d ∈ rough m (j-i) := by
      refine ⟨⟨hdn,?_⟩,?_⟩
      · have hr := n.property.1.2
        rw [hd',Last.rank_mul (pow_ne_zero _ hp.ne_zero) hdn,Last.rank_pow hp] at hr
        omega
      intro q hq hqd
      exact n.property.2 q hq (by rw [hd']; exact dvd_mul_of_dvd_right hqd _)
    exact False.elim (hne ⟨⟨d,hdg⟩, Subtype.ext hd'.symm⟩)
  · rfl

private theorem inside (hi : i ≤ j) (hp : p.Prime) (hm : m ≤ p)
    (n : rough m (j-i)) : marked m j i f (embed hi hp hm n) p = feed m j i f n p := by
  have hn : (n.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.property.1.1
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold marked embed feed atom
  dsimp
  rw [if_pos ⟨hp,dvd_mul_right _ _⟩, if_pos ⟨hp,hm⟩]
  have he : X m (p^(i+1)*n.val) = X m n.val+((i:ℝ)+1)*X m p := by
    unfold X
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _ hp') hn,Real.log_pow]
    push_cast
    ring
  rw [he,Nat.cast_mul,Nat.cast_pow]
  ring

theorem column (hi : i ≤ j) (m p : ℕ) (f : ℝ → ℝ) :
    (Summable (fun n => marked m j i f n p) ↔ Summable (fun n => feed m j i f n p)) ∧
    (∑' n, marked m j i f n p) = ∑' n, feed m j i f n p := by
  by_cases hp : p.Prime ∧ m ≤ p
  · let g := embed hi hp.1 hp.2
    have inj : Function.Injective g := by
      intro x y h
      exact Subtype.ext (Nat.mul_left_cancel (pow_pos hp.1.pos (i+1)) (congrArg Subtype.val h))
    have outside' : ∀ n ∉ Set.range g, marked m j i f n p = 0 := outside hi hp.1 hp.2
    have inside' : (fun n => marked m j i f n p) ∘ g = (fun n => feed m j i f n p) :=
      funext (inside hi hp.1 hp.2)
    constructor
    · rw [← inside']
      exact (inj.summable_iff outside').symm
    · have hs : Function.support (fun n => marked m j i f n p) ⊆ Set.range g := by
        intro n h
        by_contra hh
        exact h (outside' n hh)
      rw [← inj.tsum_eq hs, ← inside']
      rfl
  · have hm (n : rough m (j+1)) : marked m j i f n p = 0 := by
      unfold marked
      split
      · rename_i h
        exact False.elim (hp ⟨h.1,n.property.2 _ h.1 (dvd_trans
          (dvd_pow_self p (Nat.succ_ne_zero i)) h.2)⟩)
      · rfl
    simp [hm,feed,atom,hp]

theorem columns_total {α β : Type} {a : α → ℕ → ℝ} {b : β → ℕ → ℝ}
    (_ha : ∀ n p, 0 ≤ a n p) (hb : ∀ n p, 0 ≤ b n p)
    (hc : ∀ p, (Summable (fun n => a n p) ↔ Summable (fun n => b n p)) ∧
      (∑' n, a n p) = ∑' n, b n p)
    (h : Summable (Function.uncurry a)) :
    Summable (Function.uncurry b) ∧ (∑' n, ∑' p, a n p) = ∑' n, ∑' p, b n p := by
  have hA : Summable (fun x : ℕ × α => a x.2 x.1) :=
    h.comp_injective (Equiv.prodComm ℕ α).injective
  have hB : Summable (fun x : ℕ × β => b x.2 x.1) := by
    refine (summable_prod_of_nonneg (fun _ => hb _ _)).mpr ⟨?_,?_⟩
    · exact fun p => (hc p).1.mp (hA.prod_factor p)
    · exact hA.prod.congr (fun p => (hc p).2)
  have h' : Summable (Function.uncurry b) :=
    hB.comp_injective (Equiv.prodComm β ℕ).injective
  exact ⟨h',h.tsum_comm.symm.trans ((tsum_congr (fun p => (hc p).2)).trans h'.tsum_comm)⟩

theorem piece_summable (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hi : i ≤ j)
    (hg : Good m (j+1) (mark f)) : Summable (piece m j i f) := by
  have h (k : ℕ) (n : rough m (j+1)) : 0 ≤ piece m j k f n :=
    tsum_nonneg (marked_nn hf n k)
  refine Summable.of_nonneg_of_le (h i) ?_ hg
  intro n
  rw [counting]
  exact Finset.single_le_sum (fun k _ => h k n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem piece_identity (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hi : i ≤ j)
    (hg : Good m (j+1) (mark f)) :
    Good m (j-i) (conv m i f) ∧ (∑' n, piece m j i f n) = L m (j-i) (conv m i f) := by
  have ht : Summable (Function.uncurry (marked m j i f)) :=
    (summable_prod_of_nonneg (fun x => marked_nn hf x.1 i x.2)).mpr
      ⟨fun n => summable_of_ne_finset_zero (marked_support n i f),piece_summable hf hi hg⟩
  obtain ⟨ha,hb⟩ := columns_total (fun n => marked_nn hf n i) (feed_nn hf i)
    (fun p => column hi m p f) ht
  exact ⟨ha.prod.congr (feed_sum m j i f),hb.trans (tsum_congr (feed_sum m j i f))⟩

theorem renewal (m : ℕ) : Renewal m := by
  intro j f hf hg
  refine ⟨fun i hi => (piece_identity hf hi hg).1,?_⟩
  unfold L
  simp_rw [counting]
  rw [Summable.tsum_finsetSum (f := fun i => piece m j i f)
    (fun i hi => piece_summable hf (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hg)]
  exact Finset.sum_congr rfl (fun i hi => (piece_identity hf (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hg).2)

end Whole.Large
end ModuleLargeRenewal

/-! ## LargeMoment -/
section ModuleLargeMoment
/-! Averaged moments of the rough layers, and the contribution of repeated primes. -/
open Real Set
namespace Whole.Large

/-- Inputs expressed in the units of LargeKernel. -/
structure Data (m : ℕ) (δ : ℝ) : Prop where
  prime : m.Prime
  range : 0 ≤ δ ∧ δ ≤ 0.15
  discrepancy : Disc (X m) (atom m 0) δ
  repeats : Repeats m
  summable : ∀ j t, 0 < t → Good m j (recip t)
  recurrence : Renewal m

variable {m j : ℕ} {δ t h : ℝ}

theorem Data.Jgood (H : Data m δ) (j : ℕ) (ht : 1 ≤ t) (hh : 0 < h) :
    Good m j (mkMom t h) := good_mom (H.summable _ _ (by linarith)) ht hh

theorem J_nonneg (m j : ℕ) (ht : 1 ≤ t) (hh : 0 < h) : 0 ≤ J m j t h :=
  L_nonneg _ _ (fun _ hx => (mom_pos (by linarith) hh).le)

theorem Data.first_moment (H : Data m δ) (j : ℕ) (ht : 1 ≤ t) (hh : 0 < h) :
    J m j (t+1+δ) h ≤ 2*J m (j+1) t h := by
  let f := fun x => slope (x+t) h
  have ht' : 0 < t := by linarith
  have hd := H.range.1
  have hf : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => (slope_pos (by positivity) hh).le
  have hdom (x : ℝ) (hx : 0 ≤ x) : mark f x ≤ 2*mkMom t h x := slope_bound hx ht' hh
  have hg := (H.Jgood (j+1) ht hh).mul 2
  have hm : Good m (j+1) (mark f) :=
    hg.of_dom (fun x hx => mul_nonneg hx (hf x hx)) hdom
  obtain ⟨h₁,h₂⟩ := H.recurrence.first hf hm
  unfold J
  rw [← L_mul]
  refine le_trans ?_ (le_trans h₂ (L_le hm hg hdom))
  refine L_le (H.Jgood j (by linarith) hh) h₁ ?_
  intro x hx
  have ha := H.discrepancy.upper_sum (mom_tail hh) (z := x+t) (by linarith)
  have hb := H.discrepancy.lower_sum (mom_tail hh) (z := x+t) (by linarith) hd ha.1
  unfold mkMom conv f
  simp only [Nat.cast_zero,zero_add,one_mul]
  rw [show x+(t+1+δ) = x+t+(1+δ) by ring]
  convert hb using 1
  apply tsum_congr
  intro p
  rw [show x+X m p+t = x+t+X m p by ring]

theorem Data.step (H : Data m δ) (j : ℕ) (ht : 1 ≤ t) (hh : 0 < h) :
    J m j (t+1) h ≤ K*J m (j+1) t h := by
  have hd := H.range.1
  have hc : 2*J m j (t+1) h ≤ K*J m j (t+1+δ) h := by
    unfold J
    rw [← L_mul,← L_mul]
    refine L_le ((H.Jgood j (by linarith) hh).mul _) ((H.Jgood j (by linarith) hh).mul _) ?_
    intro x hx
    unfold mkMom
    rw [show x+(t+1+δ) = x+(t+1)+δ by ring]
    exact mom_step (by linarith) hh hd H.range.2
  have ha := mul_le_mul_of_nonneg_left (H.first_moment j ht hh) K_pos.le
  linarith only [hc,ha]

theorem Data.iterate (H : Data m δ) {i j : ℕ} (hi : i ≤ j) (ht : 1 ≤ t) (hh : 0 < h) :
    J m (j-i) (t+i) h ≤ K^i * J m j t h := by
  induction i generalizing t j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.cast_succ,show t+(↑i+1) = t+1+↑i by ring]
      refine (ih (Nat.le_of_succ_le_succ hi) (by linarith)).trans ?_
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (H.step j ht hh) (pow_nonneg K_pos.le _)

theorem Data.repeat_bound (H : Data m δ) (i : ℕ) (hh : 0 < h) (x : ℝ) (hx : 0 ≤ x) :
    conv m (i+1) (fun z => mom z h) x ≤
      coeff m (i+1)*mkMom (1+↑(i+1 : ℕ)) h x := by
  let f := fun p => atom m (i+1) p * mom (x+((↑(i+1 : ℕ):ℝ)+1)*X m p) h
  have hg := (H.repeats.summable i).mul_right (mkMom (1+↑(i+1 : ℕ)) h x)
  have hf : ∀ p, 0 ≤ f p := by
    intro p
    have hp := X_nonneg m p
    exact mul_nonneg (atom_nonneg _ _ _) (by unfold mom; positivity)
  have hle (p : ℕ) : f p ≤ atom m (i+1) p * mkMom (1+↑(i+1 : ℕ)) h x := by
    by_cases hp : p.Prime ∧ m ≤ p
    · refine mul_le_mul_of_nonneg_left (mom_anti (by positivity) hh ?_) (atom_nonneg _ _ _)
      have hq := X_ge_one H.prime hp.2
      have h1 : 0 ≤ (↑(i+1 : ℕ):ℝ)+1 := by positivity
      linarith [mul_le_mul_of_nonneg_left hq h1]
    · simp [f,atom,hp]
  unfold coeff
  rw [← tsum_mul_right]
  exact (Summable.of_nonneg_of_le hf hle hg).tsum_le_tsum hle hg

theorem Data.repeat_mass (H : Data m δ) {i j : ℕ} (hi : i < j) (hh : 0 < h)
    (hg : Good m (j-(i+1)) (conv m (i+1) (fun z => mom z h))) :
    L m (j-(i+1)) (conv m (i+1) (fun z => mom z h)) ≤
      coeff m (i+1)*K^(i+1)*J m j 1 h := by
  have hc : 0 ≤ coeff m (i+1) := tsum_nonneg (atom_nonneg _ _)
  have hs := H.Jgood (j-(i+1)) (t := 1+↑(i+1 : ℕ)) (by simp; positivity) hh
  refine (L_le hg (hs.mul (coeff m (i+1))) (H.repeat_bound i hh)).trans ?_
  rw [L_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.iterate hi le_rfl hh) hc

end Whole.Large
end ModuleLargeMoment

/-! ## LargeSigns -/
section ModuleLargeSigns
/-! The two strict adjacent-rank comparisons, including rank zero. -/
open Real Set
namespace Whole.Large
variable {m j : ℕ} {δ h : ℝ}

theorem moment_nonneg (hh : 0 < h) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ mom x h := by
  unfold mom; positivity

theorem mark_as_recip (hm : m.Prime) (j : ℕ) (h : ℝ) :
    term m (j+1) (mark (fun x => mom x h)) = term m (j+1) (recip h) := by
  funext n
  have h1 : 1 ≤ X m n := (X_cases hm n).resolve_left (fun h => Nat.succ_ne_zero _ h.2) |>.1
  have h2 : X m n ≠ 0 := by linarith
  unfold term mark mom recip
  rw [← mul_div_assoc, mul_one, ← div_div, div_self h2]

theorem Data.recur (H : Data m δ) (j : ℕ) (hh : 0 < h) :
    (∀ i ≤ j, Good m (j-i) (conv m i (fun x => mom x h))) ∧
    L m (j+1) (recip h) =
      ∑ i ∈ Finset.range (j+1), L m (j-i) (conv m i (fun x => mom x h)) := by
  have hg : Good m (j+1) (mark (fun x => mom x h)) := by
    unfold Good
    rw [mark_as_recip H.prime]
    exact H.summable _ _ hh
  obtain ⟨h₁,h₂⟩ := H.recurrence _ _ (moment_nonneg hh) hg
  unfold L at h₂
  rw [mark_as_recip H.prime] at h₂
  exact ⟨h₁,h₂⟩

theorem Data.upper (H : Data m δ) (j : ℕ) :
    L m j (recip (2*(1+δ))) < L m (j+1) (recip (2*(1+δ))) := by
  have hd := H.range.1
  have hh : 0 < 2*(1+δ) := by positivity
  obtain ⟨h₁,h₂⟩ := H.recur j hh
  rw [h₂,Finset.sum_range_succ',Nat.sub_zero]
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (Finset.sum_nonneg
    (fun _ _ => L_nonneg _ _ (conv_nonneg _ _ (moment_nonneg hh)))))
  refine L_lt H.prime (H.summable j _ hh) (h₁ 0 (Nat.zero_le _)) ?_
  intro x hx _
  have hs := (H.discrepancy.upper_sum (avg_tail hh) hx).1
  have hc := H.discrepancy.lower_sum (avg_tail hh) hx hd hs
  unfold conv recip
  simp only [Nat.cast_zero,zero_add,one_mul]
  exact (upper_shift hx hd).trans_le hc

def extra (j : ℕ) : ℝ := if j = 0 then 0 else 0.105

theorem Data.repeats_le (H : Data m δ) (j : ℕ) :
    L m (j+1) (recip b) ≤ L m j (conv m 0 (fun x => mom x b)) + extra j * J m j 1 b := by
  obtain ⟨h₁,h₂⟩ := H.recur j b_pos
  rw [h₂,Finset.sum_range_succ',Nat.sub_zero,add_comm]
  refine add_le_add le_rfl ?_
  have hc : (∑ i ∈ Finset.range j, coeff m (i+1)*K^(i+1)) ≤ extra j := by
    by_cases he : j = 0
    · simp [he,extra]
    · simpa [extra,he] using H.repeats.total j
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (J_nonneg _ _ le_rfl b_pos))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi =>
    H.repeat_mass (Finset.mem_range.mp hi) b_pos (h₁ _ (Finset.mem_range.mp hi)))

theorem Data.lower (H : Data m δ) (j : ℕ) :
    L m (j+1) (recip b) < L m j (recip b) := by
  have h₁ : Good m j (conv m 0 (fun x => mom x b)) := (H.recur j b_pos).1 0 (Nat.zero_le j)
  have h₂ := (H.Jgood j le_rfl b_pos).mul (extra j)
  refine (H.repeats_le j).trans_lt ?_
  unfold J
  rw [← L_mul,← L_add h₁ h₂]
  refine L_lt H.prime (h₁.add h₂) (H.summable _ _ b_pos) ?_
  intro x hx hs
  have hc := (H.discrepancy.upper_sum (avg_tail b_pos) hx).2
  have he : c j = 0.104 + extra j := by unfold c extra; split <;> norm_num
  have hg := lower_shift hx hs
  rw [he] at hg
  unfold conv mkMom recip
  simp only [Nat.cast_zero,zero_add,one_mul]
  linarith only [hc,hg]

theorem Data.signs (H : Data m δ) (j : ℕ) :
    U m (j+1) 1 (1.465 * log m) < U m j 1 (1.465 * log m) ∧
    U m j 1 (2*(1+δ)*log m) < U m (j+1) 1 (2*(1+δ)*log m) := by
  have hl := H.lower j
  have hu := H.upper j
  rw [U_scale H.prime, U_scale H.prime] at hl hu
  exact ⟨lt_of_mul_lt_mul_left hl (log_pos_of_prime H.prime).le,
    lt_of_mul_lt_mul_left hu (log_pos_of_prime H.prime).le⟩

end Whole.Large
end ModuleLargeSigns

/-! ## LargeSummability -/
section ModuleLargeSummability
/-! Absolute convergence follows by induction on rank, using the same prime estimates. -/
open Real Set
namespace Whole.Large

variable {m i j : ℕ} {δ h : ℝ} {f : ℝ → ℝ}

theorem pieces_of_feeds (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hi : i ≤ j)
    (hg : Good m (j-i) (conv m i f))
    (hs : ∀ n, Summable (feed m j i f n)) :
    Summable (piece m j i f) := by
  have ht : Summable (Function.uncurry (feed m j i f)) :=
    (summable_prod_of_nonneg (fun x => feed_nn hf i x.1 x.2)).mpr
      ⟨hs,Summable.congr hg (fun n => (feed_sum m j i f n).symm)⟩
  have hc (p : ℕ) := column hi m p f
  have ht' := columns_total (feed_nn hf i) (fun n => marked_nn hf n i)
    (fun p => ⟨(hc p).1.symm,(hc p).2.symm⟩) ht
  exact ht'.1.prod

theorem prime_convolution (hm : m.Prime) (hd : Disc (X m) (atom m 0) δ)
    (hr : Repeats m) (hh : 0 < h) (i : ℕ) :
    ∃ C, ∀ x, 0 ≤ x →
      Summable (fun p => atom m i p * mom (x+((i:ℝ)+1)*X m p) h) ∧
      conv m i (fun z => mom z h) x ≤ C*recip 1 x := by
  cases i with
  | zero =>
    refine ⟨1+0.104,fun x hx => ?_⟩
    have hs := hd.upper_sum (avg_tail hh) hx
    unfold conv recip
    simp only [Nat.cast_zero,zero_add,one_mul]
    have ha := (avg_tail hh).upper (x+1) (by linarith)
    have hb := (mom_tail hh).upper (x+1) (by linarith)
    exact ⟨hs.1,by linarith only [hs.2,ha,hb]⟩
  | succ i =>
    refine ⟨coeff m (i+1),fun x hx => ?_⟩
    let g := fun p => atom m (i+1) p * mom (x+((↑(i+1 : ℕ):ℝ)+1)*X m p) h
    have hg := (hr.summable i).mul_right (recip 1 x)
    have hf : ∀ p, 0 ≤ g p := by
      intro p
      have hp := X_nonneg m p
      exact mul_nonneg (atom_nonneg _ _ _) (by unfold mom; positivity)
    have hle (p : ℕ) : g p ≤ atom m (i+1) p * recip 1 x := by
      by_cases hp : p.Prime ∧ m ≤ p
      · have hq := X_ge_one hm hp.2
        refine mul_le_mul_of_nonneg_left ?_ (atom_nonneg _ _ _)
        refine le_trans (mom_anti (x := x+1) (by positivity) hh ?_)
          ((mom_tail hh).upper _ (by linarith))
        have h' := mul_le_mul_of_nonneg_left hq
          (show (0:ℝ) ≤ (↑(i+1 : ℕ):ℝ)+1 by positivity)
        linarith [Nat.cast_nonneg (α:=ℝ) (i+1)]
      · simp [g,atom,hp]
    have hs := Summable.of_nonneg_of_le hf hle hg
    refine ⟨hs,?_⟩
    unfold coeff
    rw [← tsum_mul_right]
    exact hs.tsum_le_tsum hle hg

theorem good_recip (hm : m.Prime) (hd : Disc (X m) (atom m 0) δ)
    (hr : Repeats m) (j : ℕ) (h : ℝ) (hh : 0 < h) : Good m j (recip h) := by
  induction j using Nat.strong_induction_on generalizing h with
  | h j ih =>
    cases j with
    | zero =>
      let a : rough m 0 := ⟨1,⟨⟨by decide,by simp [rank]⟩,fun p hp h =>
        False.elim (hp.ne_one (Nat.eq_one_of_dvd_one h))⟩⟩
      refine summable_of_ne_finset_zero (s := {a}) ?_
      intro n hn
      have h1 : n = a := Subtype.ext (Last.one_of_rank n.property.1)
      exact False.elim (hn (by simp [h1]))
    | succ j =>
      have hs (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
          Summable (piece m j i (fun x => mom x h)) := by
        obtain ⟨C,hC⟩ := prime_convolution hm hd hr hh i
        have hg := (ih (j-i) (by omega) 1 (by norm_num)).mul C
        apply pieces_of_feeds (moment_nonneg hh) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        · exact hg.of_dom (conv_nonneg _ _ (moment_nonneg hh)) (fun x hx => (hC x hx).2)
        · intro n
          exact (hC _ (X_nonneg _ n.val)).1.div_const n.val
      have hsum := summable_sum hs
      unfold Good
      rw [← mark_as_recip hm j h]
      exact hsum.congr (fun n => (counting n _).symm)

end Whole.Large
end ModuleLargeSummability

/-! ## LargePrime -/
section ModuleLargePrime
/-! Prime-weight discrepancy at the jumps, and the rational finite tests. -/
open Real Set Filter
namespace Whole.Large

def raw (m p : ℕ) : ℝ :=
  if p.Prime ∧ m ≤ p then log p / p else 0
def T : ℝ := log 317
def delta (m : ℕ) : ℝ := if m = 11 then 0.138 else 0.150

/-- The discrete endpoints of the Rosser--Schoenfeld partial-summation estimate.
We only need the left limit before p and the value at p. -/
def RS : Prop := ∀ (a p : ℕ), 317 ≤ a → a ≤ p → p.Prime →
  log p-log a-1/log a ≤ cum (raw (a+1)) p ∧
  cum (raw a) (p+1) ≤ log p-log a+1/log a

/-- The two finite weighted prime-sum tests at a cutoff at most 317. -/
def FiniteDisc (m : ℕ) (δ : ℝ) : Prop := m ≤ 317 →
  (∀ p : ℕ, p.Prime → m ≤ p → p ≤ 317 →
    log p-(1+δ)*log m ≤ cum (raw m) p ∧
    cum (raw m) (p+1) ≤ log p-log m+0.104*log m) ∧
  T-(1+δ)*log m+1/T ≤ cum (raw m) 318 ∧
  cum (raw m) 318 ≤ T-log m+0.104*log m-1/T

theorem T_bounds : 5 < T ∧ T ≤ 9 := by
  have l : (2:ℝ)/3 < log 2 := by
    have h := log_lower (x:=1) (by norm_num)
    norm_num at h
    exact h
  have u : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (x:=2) (by norm_num)]
  have hl := Real.log_le_log (x := (2:ℝ)^8) (y := 317) (by norm_num) (by norm_num)
  have hu := Real.log_le_log (x := 317) (y := (2:ℝ)^9) (by norm_num) (by norm_num)
  rw [Real.log_pow] at hl hu
  unfold T
  constructor <;> norm_num at * <;> linarith

theorem delta_bounds (m : ℕ) : 0.104 ≤ delta m ∧ delta m ≤ 0.15 := by
  unfold delta; split <;> norm_num

theorem raw_nn (m n : ℕ) : 0 ≤ raw m n := by
  unfold raw
  split
  · exact div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem cum_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    cum (raw b) n ≤ cum (raw a) n := by
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : p.Prime ∧ b ≤ p
  · simp [raw, hp, h.trans hp.2]
  · simpa only [raw,if_neg hp] using (raw_nn a p)

theorem cum_split {m k n : ℕ} (hm : m ≤ k) (hk : k ≤ n) :
    cum (raw m) n = cum (raw m) k + cum (raw k) n := by
  induction n, hk using Nat.le_induction with
  | base =>
    have h : cum (raw k) k = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [raw,not_le_of_gt (Finset.mem_range.mp hp)]
    rw [h,add_zero]
  | succ n hn ih =>
    rw [cum_succ,ih,cum_succ,add_assoc]
    simp [raw,hn,hm.trans hn]

theorem prime_unbounded (m : ℕ) {a : ℝ}
    (h : ∀ p : ℕ, p.Prime → m ≤ p → log p-a ≤ cum (raw m) p)
    (t : ℝ) : ∃ N, t ≤ cum (raw m) N := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (t+a))
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (max m n)
  have hpm : m ≤ p := le_trans (le_max_left _ _) hp
  have hpn : n ≤ p := le_trans (le_max_right _ _) hp
  have h1 := Real.log_le_log (Real.exp_pos _) (le_trans hn.le (Nat.cast_le.mpr hpn))
  rw [Real.log_exp] at h1
  exact ⟨p,by linarith [h p hpp hpm]⟩

theorem rs_disc (rs : RS) {m : ℕ} (fd : FiniteDisc m (delta m))
    (p : ℕ) (hp : p.Prime) (hle : m ≤ p) :
    log p-(1+delta m)*log m ≤ cum (raw m) p ∧
    cum (raw m) (p+1) ≤ log p-log m+0.104*log m := by
  by_cases h : m ≤ 317
  · obtain ⟨hl,ha,hb⟩ := fd h
    by_cases ht : p ≤ 317
    · exact hl p hp hle ht
    obtain ⟨hc,hd⟩ := rs 317 p le_rfl (by omega) hp
    norm_num at hc hd
    rw [cum_split (k := 318) (by omega) (by omega),
        cum_split (k := 318) (n:=p+1) (by omega) (by omega)]
    unfold T at ha hb; simp only [one_div] at ha hb
    constructor
    · linarith
    · linarith [cum_mono (a:=317) (b:=318) (by omega) (p+1)]
  obtain ⟨ha,hb⟩ := rs m p (by omega) hle hp
  have hm : T ≤ log m := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 317 ≤ m by omega))
  have hM : 5 < log m := T_bounds.1.trans_le hm
  have h1 : 1/log m ≤ 0.104*log m := by
    rw [div_le_iff₀ (by linarith : 0 < log m)]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right (delta_bounds m).1 (by linarith : 0 ≤ log m)
  constructor
  · linarith [cum_mono (Nat.le_succ m) p]
  · linarith

theorem cum_atom (m n : ℕ) : cum (atom m 0) n = cum (raw m) n / log m := by
  unfold cum
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p _
  unfold atom raw X
  split <;> ring

theorem discrepancy (rs : RS) {m : ℕ} (hm : m.Prime) (fd : FiniteDisc m (delta m)) :
    Disc (X m) (atom m 0) (delta m) := by
  have ha (p : ℕ) (h : 0 < atom m 0 p) : p.Prime ∧ m ≤ p := by
    by_contra hp
    simp [atom,hp] at h
  have H := log_pos_of_prime hm
  refine ⟨atom_nonneg _ _, fun p hp => X_ge_one hm (ha p hp).2, ?_,?_,?_⟩
  · intro p hp
    have h := (rs_disc rs fd p (ha p hp).1 (ha p hp).2).1
    rw [cum_atom]
    unfold X
    field_simp
    linarith
  · intro p hp
    have h := (rs_disc rs fd p (ha p hp).1 (ha p hp).2).2
    rw [cum_atom]
    unfold X
    field_simp
    linarith
  · intro t
    obtain ⟨N,hN⟩ := prime_unbounded m
      (fun p hp h => (rs_disc rs fd p hp h).1) (t*log m)
    exact ⟨N,by rw [cum_atom,le_div_iff₀ H]; exact hN⟩

end Whole.Large
end ModuleLargePrime

/-! ## LargeTail -/
section ModuleLargeTail
/-! The repeated-prime tail at the cutoff 317. -/
open Real Set
namespace Whole.Large

def repeated (p : ℕ) : ℝ := K * raw 11 p / ((p:ℝ)-K)
def FiniteRepeat : Prop :=
  cum repeated 318 + K*(1+1/T)/(317-K) ≤ 0.105*log 11

theorem repeated_nn (p : ℕ) : 0 ≤ repeated p := by
  by_cases hp : p.Prime ∧ 11 ≤ p
  · have h : (11:ℝ) ≤ p := by exact_mod_cast hp.2
    exact div_nonneg (mul_nonneg K_pos.le (raw_nn _ _)) (by unfold K; linarith)
  · simp [repeated,raw,hp]

private def Q (s : ℝ) := exp (-max (s-1/T) 0) + max (1/T-s) 0

private theorem Q_step {u v z : ℝ} (hu : u ≤ v) (hz : 0 ≤ z) (hv : v-1/T ≤ z) :
    (v-u)*exp (-z) ≤ Q u - Q v := by
  let a := max (u-1/T) 0
  let b' := max (v-1/T) 0
  let c := max (1/T-u) 0
  let d := max (1/T-v) 0
  have hab : a ≤ b' := max_le_max (by linarith) le_rfl
  have hb : b' ≤ z := max_le hv hz
  have hcd : d ≤ c := max_le_max (by linarith) le_rfl
  have hid : v-u = (b'-a)+(c-d) := by
    dsimp [a,b',c,d]
    simp only [max_def]
    split_ifs <;> linarith
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b'-a)) (exp_pos (-b')).le
  rw [← Real.exp_add, show b'-a + -b' = -a by ring] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb)) (sub_nonneg.mpr hab)
  have h₃ := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
    (sub_nonneg.mpr hcd)
  rw [hid]
  change _ ≤ exp (-a)+c-(exp (-b')+d)
  linarith only [h₁,h₂,h₃]

private theorem Q_nn (s : ℝ) : 0 ≤ Q s :=
  add_nonneg (exp_pos _).le (le_max_right _ _)

private theorem prime_step (rs : RS) (n : ℕ) (hn : 318 ≤ n) :
    repeated n ≤ K/(317-K) * (Q (cum (raw 318) n) - Q (cum (raw 318) (n+1))) := by
  rw [cum_succ]
  by_cases hp : n.Prime
  · have hm : 317 ≤ n := by omega
    have h1 : (317:ℝ) ≤ n := by exact_mod_cast hm
    have h2 : 0 < (n:ℝ) := by linarith
    have hk : 0 < 317-K := by unfold K; norm_num
    have hz : 0 ≤ log n - T := sub_nonneg.mpr (log_le_log (by norm_num) h1)
    have hv : cum (raw 318) n + raw 318 n - 1/T ≤ log n - T := by
      rw [← cum_succ]
      have hs := (rs 317 n le_rfl hm hp).2
      rw [show ((317:ℕ):ℝ) = 317 by norm_num] at hs
      unfold T
      linarith [cum_mono (a:=317) (b:=318) (by omega) (n+1)]
    have hq := Q_step (le_add_of_nonneg_right (raw_nn 318 n)) hz hv
    rw [add_sub_cancel_left,neg_sub,Real.exp_sub,T,Real.exp_log (by norm_num),
      Real.exp_log h2] at hq
    have ht : raw 11 n = raw 318 n := by simp [raw,hp,hn,show 11 ≤ n by omega]
    have he : 317/((317-K)*n) ≥ 1/((n:ℝ)-K) := by
      rw [ge_iff_le,div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [K_pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (div_pos K_pos hk).le)
    unfold repeated
    rw [ht]
    convert mul_le_mul_of_nonneg_left he (mul_nonneg K_pos.le (raw_nn 318 n)) using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  · simp [repeated,raw,hp]

theorem tail_prefix (rs : RS) (f : FiniteRepeat) (N : ℕ) :
    cum repeated N ≤ 0.105*log 11 := by
  have ht : 0 < T := by linarith [T_bounds.1]
  have hk : 0 < K/(317-K) := by norm_num [K]
  have hb : K*(1+1/T)/(317-K) = K/(317-K) * Q (cum (raw 318) 318) := by
    have he : cum (raw 318) 318 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [raw,not_le_of_gt (Finset.mem_range.mp hp)]
    have hi : 0 ≤ 1/T := by positivity
    simp only [Q,he,zero_sub,sub_zero,max_eq_right (neg_nonpos.mpr hi),
      max_eq_left hi,neg_zero,Real.exp_zero]
    ring
  unfold FiniteRepeat at f
  rw [hb] at f
  by_cases hN : N ≤ 318
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      (fun n _ _ => repeated_nn n)).trans
      (le_trans (le_add_of_nonneg_right (mul_nonneg hk.le (Q_nn _))) f)
  have h : 318 ≤ N := by omega
  have aux : cum repeated N + K/(317-K) * Q (cum (raw 318) N) ≤ 0.105*log 11 := by
    clear hN
    induction N, h using Nat.le_induction with
    | base => exact f
    | succ n hn ih =>
      rw [cum_succ repeated]
      linarith only [ih,prime_step rs n hn]
  exact (le_add_of_nonneg_right (mul_nonneg hk.le (Q_nn _))).trans aux

end Whole.Large
end ModuleLargeTail

/-! ## LargeGeometric -/
section ModuleLargeGeometric
/-! Geometric summation of repeated prime powers. -/
open Real Set Filter
namespace Whole.Large

variable {m : ℕ}

private theorem repeat_step (h : 11 ≤ m) {p : ℕ} (hp : p.Prime ∧ m ≤ p) (i : ℕ) :
    atom m (i+1) p * K^(i+1) = repeated p / log m *
      ((K/(p:ℝ))^i - (K/(p:ℝ))^(i+1)) := by
  have hp' : (11:ℝ) ≤ p := by exact_mod_cast h.trans hp.2
  have hn : 0 < (p:ℝ) := by linarith
  have hk : 0 < (p:ℝ)-K := by unfold K; linarith
  have hm : 0 < log m := log_pos (by exact_mod_cast show 1 < m by omega)
  unfold atom repeated raw X
  rw [if_pos hp,if_pos ⟨hp.1,h.trans hp.2⟩]
  rw [div_pow,div_pow,pow_succ (p:ℝ) (i+1),pow_succ (p:ℝ) i,pow_succ K i]
  field_simp

theorem repeat_row (h : 11 ≤ m) (p j : ℕ) :
    (∑ i ∈ Finset.range j, atom m (i+1) p * K^(i+1)) ≤ repeated p / log m := by
  have hm : 0 < log m := log_pos (by exact_mod_cast show 1 < m by omega)
  have hn := div_nonneg (repeated_nn p) hm.le
  by_cases hp : p.Prime ∧ m ≤ p
  · simp_rw [repeat_step h hp]
    rw [← Finset.mul_sum,Finset.sum_range_sub',pow_zero]
    exact mul_le_of_le_one_right hn (sub_le_self _ (pow_nonneg
      (div_nonneg K_pos.le (Nat.cast_nonneg _)) _))
  · simpa [atom,hp] using hn

theorem repeat_control (rs : RS) (hf : FiniteRepeat) (h : 11 ≤ m) : Repeats m := by
  have hm : 0 < log m := log_pos (by exact_mod_cast show 1 < m by omega)
  have hs := summable_of_sum_range_le repeated_nn (tail_prefix rs hf)
  have hsum : ∑' p, repeated p ≤ 0.105*log 11 :=
    le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall (tail_prefix rs hf))
  have hsa (i : ℕ) : Summable (fun p => atom m (i+1) p * K^(i+1)) := by
    have hn (i p : ℕ) := mul_nonneg (atom_nonneg m (i+1) p) (pow_nonneg K_pos.le (i+1))
    refine Summable.of_nonneg_of_le (hn i) ?_ (hs.div_const (log m))
    intro p
    exact le_trans (Finset.single_le_sum (fun k _ => hn k p)
      (Finset.mem_range.mpr (Nat.lt_succ_self i))) (repeat_row h p (i+1))
  constructor
  · intro i
    exact (summable_mul_right_iff (pow_ne_zero (i+1) K_pos.ne')).mp (hsa i)
  · intro j
    have hsj := summable_sum (s := Finset.range j) (fun i _ => hsa i)
    have he := hsj.tsum_le_tsum (fun p => repeat_row h p j) (hs.div_const (log m))
    rw [Summable.tsum_finsetSum (f := fun i p => atom m (i+1) p * K^(i+1))
      (fun i _ => hsa i)] at he
    simp only [tsum_mul_right] at he
    refine le_trans he ?_
    rw [tsum_div_const,div_le_iff₀ hm]
    exact hsum.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by norm_num) (by exact_mod_cast h)) (by norm_num))

end Whole.Large
end ModuleLargeGeometric

/-! ## Large -/
section ModuleLarge
/-! Lemma 5, conditional only on explicit prime estimates and width data. -/
open Real Set
namespace Whole.Large

variable {m r : ℕ}

theorem verified_data (rs : RS) (fr : FiniteRepeat) (hm : m.Prime) (h : 11 ≤ m)
    (fd : FiniteDisc m (delta m)) : Data m (delta m) := by
  have hd := discrepancy rs hm fd
  have hr := repeat_control rs fr h
  exact ⟨hm,⟨le_trans (by norm_num) (delta_bounds m).1,(delta_bounds m).2⟩,
    hd,hr,good_recip hm hd hr,renewal m⟩

theorem signs (rs : RS) (fr : FiniteRepeat) (hm : m.Prime) (h : 11 ≤ m)
    (fd : FiniteDisc m (delta m)) (j : ℕ) :
    U m (j+1) 1 (1.465 * log m) < U m j 1 (1.465 * log m) ∧
    U m j 1 (2*(1+delta m)*log m) < U m (j+1) 1 (2*(1+delta m)*log m) :=
  (verified_data rs fr hm h fd).signs j

theorem summable (rs : RS) (fr : FiniteRepeat) (hm : m.Prime) (h : 11 ≤ m)
    (fd : FiniteDisc m (delta m)) (j : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Summable (fun n : rough m j => wt 1 a n.val) := by
  have hM := log_pos_of_prime hm
  have hg := (verified_data rs fr hm h fd).summable j 1 (by norm_num)
  have hg' := hg.mul (2/log m)
  have hz (n : rough m j) : 0 ≤ wt 1 a n.val :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (add_nonneg ha (log_natCast_nonneg _))
  rcases j with _|j
  · let x : rough m 0 := ⟨1,⟨⟨by decide,by simp [rank]⟩,fun p hp h =>
        False.elim (hp.ne_one (Nat.eq_one_of_dvd_one h))⟩⟩
    refine summable_of_ne_finset_zero (s := {x}) ?_
    intro n hn
    have h1 : n = x := Subtype.ext (Last.one_of_rank n.property.1)
    exact False.elim (hn (by simp [h1]))
  refine Summable.of_nonneg_of_le hz ?_ hg'
  intro n
  have h1 : 1 ≤ X m n := ((X_cases hm n).resolve_left (fun h => Nat.succ_ne_zero _ h.2)).1
  unfold X at h1
  rw [one_le_div hM] at h1
  have hh := hM.trans_le h1
  have hn : 0 < (n.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero n.property.1.1
  unfold wt term recip X
  rw [Real.rpow_neg_one]
  field_simp
  linarith

def FiniteWidth (r m : ℕ) : Prop :=
  m ≤ 317 → (2*(1+delta m)-1.465)*log m < log r

theorem width (hm : m.Prime) (hr : r.Prime) (hw : FiniteWidth r m)
    (bertrand : 317 < m → m ≤ 2*r) :
    2*(1+delta m)*log m - 1.465*log m < log r := by
  by_cases hl : m ≤ 317
  · rw [← sub_mul]
    exact hw hl
  have ht : (2:ℝ)^8 ≤ m := by exact_mod_cast (show 2^8 ≤ m by omega)
  have h1 := log_le_log (by norm_num) ht
  rw [log_pow] at h1
  norm_num at h1
  have h2 : (m:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast bertrand (by omega)
  have h3 := log_le_log (by exact_mod_cast hm.pos) h2
  rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hr.ne_zero)] at h3
  have hM := log_pos_of_prime hm
  linarith [mul_le_mul_of_nonneg_right (delta_bounds m).2 hM.le]

theorem interval (rs : RS) (fr : FiniteRepeat) (hm : m.Prime) (h : 11 ≤ m)
    (fd : FiniteDisc m (delta m)) (hr : r.Prime) (hw : FiniteWidth r m)
    (bertrand : 317 < m → m ≤ 2*r) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + log r ∧
      ∀ ℓ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi := by
  have hM := log_pos_of_prime hm
  have hd := mul_le_mul_of_nonneg_right (delta_bounds m).1 hM.le
  refine ⟨1.465*log m, 2*(1+delta m)*log m, by positivity, by linarith,
    by linarith [width hm hr hw bertrand],?_⟩
  have hlow : StrictAnti (fun j => U m j 1 (1.465*log m)) :=
    strictAnti_nat_of_succ_lt (fun j => (signs rs fr hm h fd j).1)
  have hhigh : StrictMono (fun j => U m j 1 (2*(1+delta m)*log m)) :=
    strictMono_nat_of_lt_succ (fun j => (signs rs fr hm h fd j).2)
  exact fun ℓ k hk => ⟨hlow hk,hhigh (show ℓ < k-1 by omega)⟩

end Whole.Large
end ModuleLarge

/-! ## LargeWidth -/
section ModuleLargeWidth
/-! Finite prime intervals for the width check. Each interval is certified
by a single earlier prime and an exact integer power comparison. -/
open Real
namespace Whole.Large

private theorem width_bound {m r q n a d : ℕ} (hm : m.Prime)
    (hn : m ≤ n) (hq : q.Prime) (hqm : q < m)
    (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p)
    (hp : n^a < q^d) : (a:ℝ)*log m < (d:ℝ)*log r := by
  have hqr : q ≤ r := le_of_not_gt (fun h => hqm.not_ge (prev q hq h))
  have hmn : (m:ℝ)^a ≤ (n:ℝ)^a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  have hpr : (n:ℝ)^a < (q:ℝ)^d := by exact_mod_cast hp
  have hqr' : (q:ℝ)^d ≤ (r:ℝ)^d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqr) _
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm.pos
  rw [← log_pow,← log_pow]
  exact Real.log_lt_log (pow_pos hpos _) ((hmn.trans_lt hpr).trans_le hqr')

set_option maxRecDepth 8000 in theorem finite_width {m r : ℕ} (hm : m.Prime) (h : 11 ≤ m)
    (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (hs : m ≤ 317) :
    (2*(1+delta m)-1.465)*log m < log r := by
  by_cases he : m = 11
  · have hw := width_bound hm (n:=11) (q:=7) (a:=73) (d:=90)
      (by omega) (by decide) (by omega) prev (by decide)
    have hM := log_pos_of_prime hm; norm_num [delta,he] at hw hM ⊢
    linarith
  have hM := log_pos_of_prime hm; simp only [delta,if_neg he]
  by_cases h1 : m ≤ 17
  · have hw := width_bound hm (n:=17) (q:=11) (a:=21) (d:=25)
      h1 (by decide) (by omega) prev (by decide)
    norm_num at hw; linarith
  by_cases h2 : m ≤ 29
  · have hw := width_bound hm (n:=29) (q:=17) (a:=21) (d:=25)
      h2 (by decide) (by omega) prev (by decide)
    norm_num at hw; linarith
  by_cases h3 : m ≤ 55
  · have hw := width_bound hm (n:=55) (q:=29) (a:=21) (d:=25)
      h3 (by decide) (by omega) prev (by decide)
    norm_num at hw; linarith
  by_cases h4 : m ≤ 110
  · have hw := width_bound hm (n:=110) (q:=53) (a:=21) (d:=25)
      h4 (by decide) (by omega) prev (by decide)
    norm_num at hw; linarith
  by_cases h5 : m ≤ 255
  · have hw := width_bound hm (n:=255) (q:=109) (a:=21) (d:=25)
      h5 (by decide) (by omega) prev (by decide)
    norm_num at hw; linarith
  have hw := width_bound hm (n:=317) (q:=251) (a:=21) (d:=25)
    hs (by decide) (by omega) prev (by decide)
  norm_num at hw; linarith

end Whole.Large
end ModuleLargeWidth

/-! ## LargeBertrand -/
section ModuleLargeBertrand
/-! Derive the needed case of Bertrand directly from the already-used prime estimate. -/
open Real
namespace Whole.Large

variable {r m : ℕ}

set_option maxRecDepth 8000 in
private theorem prime317 : Nat.Prime 317 := by decide

theorem bertrand (rs : RS) (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (hh : 317 < m) : m ≤ 2*r := by
  have hr' : 317 ≤ r := le_of_not_gt (fun h => hh.not_ge (prev 317 prime317 h))
  have hz : cum (raw (r+1)) m = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hn : ¬(p.Prime ∧ r+1 ≤ p) := fun he =>
      (Finset.mem_range.mp hp).not_ge (prev p he.1 he.2)
    exact if_neg hn
  have hs := (rs r m hr' hrm.le hm).1
  rw [hz] at hs
  have hr5 : 5 < log r := T_bounds.1.trans_le (Real.log_le_log
    (by norm_num) (by exact_mod_cast hr'))
  have h1 : 1/log r ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hr5.le
  have h2 := log_lower (x:=1) (by norm_num)
  norm_num at h2
  have h₀ : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hlog : log m ≤ log (2*(r:ℝ)) := by
    rw [Real.log_mul (by norm_num) h₀.ne']
    linarith
  have hle := (Real.log_le_log_iff (by exact_mod_cast hm.pos) (by positivity)).mp hlog
  exact_mod_cast hle

theorem full_interval (rs : RS) (fr : FiniteRepeat) (hm : m.Prime) (h : 11 ≤ m)
    (fd : FiniteDisc m (delta m)) (hr : r.Prime) (hrm : r < m)
    (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + log r ∧
      ∀ ℓ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi :=
  interval rs fr hm h fd hr (finite_width hm h prev) (bertrand rs hr hm hrm prev)

end Whole.Large
end ModuleLargeBertrand

/-! ## LargeRosser -/
section ModuleLargeRosser
/-! A discrete partial summation proof from the reciprocal-prime bound. -/
open Real
namespace Whole.Large

def pr (p : ℕ) := if p.Prime then (1:ℝ)/p else 0
def err (B : ℝ) (n i : ℕ) := cum pr i - log (log n) - B
def Rosser : Prop := ∃ B : ℝ, ∀ n : ℕ, 317 ≤ n →
  |err B n n| ≤ 1/(2*(log n)^2) ∧ |err B n (n+1)| ≤ 1/(2*(log n)^2)

private def corr (B : ℝ) (n : ℕ) :=
  cum (raw 0) n - log n - log n * err B n n

private theorem corr_after (B : ℝ) (n : ℕ) :
    corr B n = cum (raw 0) (n+1) - log n - log n * err B n (n+1) := by
  unfold corr err
  rw [cum_succ,cum_succ]
  have he : raw 0 n = log n * pr n := by
    by_cases h : n.Prime <;> simp [raw,pr,h,div_eq_mul_inv]
  rw [he]
  ring

private theorem local_error {x y q : ℝ} (hx : 1 ≤ x) (hxy : x < y)
    (hu : q-log x ≤ 1/(2*x^2)) (hl : -(1/(2*y^2)) ≤ q-log y) :
    |x-y+(x-y)*q + y*log y - x*log x| ≤ 1/(2*x)-1/(2*y) := by
  have hxp : 0 < x := by linarith
  have hyp := hxp.trans hxy
  have hdy := sub_pos.mpr hxy
  have hlog := log_lower (div_pos hdy hxp)
  rw [show 1+(y-x)/x = y/x by field_simp; ring,
      log_div hyp.ne' hxp.ne',
      show 2*((y-x)/x)/(2+(y-x)/x) = 2*(y-x)/(x+y) by field_simp; ring] at hlog
  have hsize : x+y ≤ 2*x^2*y := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ x^2 by nlinarith) hyp.le]
  have hcorr : (y-x)/(2*x^2) - (1/(2*x)-1/(2*y)) ≤
        y*(2*(y-x)/(x+y)) - (y-x) := by
    have hq := mul_le_mul_of_nonneg_left hsize hdy.le
    field_simp
    linarith only [hq]
  have hcorr' : (y-x)/(2*y^2) ≤ 1/(2*x)-1/(2*y) := by
    field_simp
    nlinarith [sq_nonneg (y-x)]
  have hlog' := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [log_div hyp.ne' hxp.ne'] at hlog'
  have h1 := mul_le_mul_of_nonneg_left hu hdy.le
  have h2 := mul_le_mul_of_nonneg_left hl hdy.le
  have h3 := mul_le_mul_of_nonneg_left hlog' hxp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hxp.ne'] at h3
  rw [mul_one_div] at h1
  rw [mul_neg,mul_one_div] at h2
  exact abs_le.mpr ⟨by linarith only [h1,hcorr,mul_lt_mul_of_pos_left hlog hyp],
    by linarith only [h2,h3,hcorr']⟩

private theorem log5 {a : ℕ} (h : 317 ≤ a) : 5 < log a :=
  T_bounds.1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h))

private theorem corr_bound {B : ℝ}
    (H : ∀ n : ℕ, 317 ≤ n →
      |err B n n| ≤ 1/(2*(log n)^2) ∧ |err B n (n+1)| ≤ 1/(2*(log n)^2))
    {a p : ℕ} (ha : 317 ≤ a) (hap : a ≤ p) :
    |corr B p-corr B a| ≤ 1/(2*log a)-1/(2*log p) := by
  induction p,hap using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have han := ha.trans hn
    have hl := (abs_le.mp (H (n+1) (by omega)).1).1
    have hu := (abs_le.mp (H n han).2).2
    unfold err at hl hu
    have hxy : log n < log ((n+1:ℕ):ℝ) :=
      log_lt_log (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast Nat.lt_succ_self n)
    have hstep := local_error (q := cum pr (n+1)-B)
      (show 1 ≤ log n by linarith [log5 han]) hxy (by linarith) (by linarith)
    have hstep' : |corr B (n+1) - corr B n| ≤ 1/(2*log n)-1/(2*log ((n+1:ℕ):ℝ)) := by
      rw [corr_after B n]
      unfold corr err
      convert hstep using 2
      ring
    linarith only [abs_sub_le (corr B (n+1)) (corr B n) (corr B a), hstep',ih]

private theorem error_scale {x e : ℝ} (hx : 0 < x)
    (he : |e| ≤ 1/(2*x^2)) : |x*e| ≤ 1/(2*x) := by
  rw [abs_mul,abs_of_pos hx]
  refine (mul_le_mul_of_nonneg_left he hx.le).trans_eq ?_
  field_simp

theorem rs_of_rosser (hr : Rosser) : RS := by
  obtain ⟨B,H⟩ := hr
  intro a p ha hap _hp
  have hap' : a+1 ≤ p ∨ a = p := by omega
  have hx : 0 < log a := by linarith [log5 ha]
  have hy : 0 < log p := by linarith [log5 (ha.trans hap)]
  have hb := corr_bound H ha hap
  have hu := (abs_le.mp hb).2
  have hl := (abs_le.mp hb).1
  have e : 2*(1/(2*log a)) = 1/log a := by field_simp
  constructor
  · rcases hap' with ht|rfl
    · have h1 := (abs_le.mp (error_scale hx (H a ha).2)).2
      have h2 := (abs_le.mp (error_scale hy (H p (ha.trans hap)).1)).1
      rw [corr_after B a] at hl
      unfold corr at hl
      rw [cum_split (m:=0) (Nat.zero_le (a+1)) ht] at hl
      linarith
    · have h0 : 0 ≤ cum (raw (a+1)) a := Finset.sum_nonneg (fun _ _ => raw_nn _ _)
      linarith [show 0 < 1/log a by positivity]
  · have h1 := (abs_le.mp (error_scale hx (H a ha).1)).1
    have h2 := (abs_le.mp (error_scale hy (H p (ha.trans hap)).2)).2
    rw [corr_after B p] at hu
    unfold corr at hu
    rw [cum_split (m:=0) (Nat.zero_le a) (show a ≤ p+1 by omega)] at hu
    linarith

end Whole.Large
end ModuleLargeRosser

/-! ## SmallTail -/
section ModuleSmallTail
/-! Lemma 6. All constants below are exact. We take the analytic expansion
and the enclosures of the constants as inputs, then prove the tail signs
and the quantitative estimate needed for the first eight comparisons. -/

namespace Whole.Small

def Cutoff (m : ℕ) := m = 3 ∨ m = 5 ∨ m = 7

def lo (m : ℕ) : ℝ := if m = 3 then 0.73 else if m = 5 then 2.55 else 3.10
def hi (m : ℕ) : ℝ := if m = 3 then 1.42 else if m = 5 then 3.60 else 4.65
def first (m : ℕ) : ℕ := if m = 3 then 8 else 0

def initial : ℕ → ℝ
  | 0 => 1.65
  | 1 => 1.65
  | 2 => 1.53
  | 3 => 1.41
  | 4 => 1.29
  | 5 => 1.17
  | 6 => 1.07
  | 7 => 0.97
  | _ => 0.73

def margin : ℝ := 1/10^30
def decay (j : ℕ) : ℝ := (1/2)^(j+1)
def err (j : ℕ) : ℝ := 10^13 * (5/14)^j

def Xrange (m : ℕ) (X : ℝ) : Prop :=
  (m = 3 → 0.81 < X ∧ X < 0.84) ∧ (m = 5 → 3.00 < X ∧ X < 3.04) ∧
  (m = 7 → 4.07 < X ∧ X < 4.11)

/-- A, B, X correspond to G(1,0), G(2,0), X_m. The error has ratio
1/2.8 = 5/14. Only the tail starting at rank 128 is needed. -/
def TailExpansion : Prop :=
  ∀ m, Cutoff m → ∃ A B X : ℝ,
    1/20 < B ∧ (m = 3 → A = 1/2 ∧ B < 3) ∧ Xrange m X ∧
    ∀ h : ℝ, 0.73 ≤ h → h ≤ 4.65 → ∀ j : ℕ, 128 ≤ j →
      |U m j 1 h - (A + decay j * B * (X-h))| ≤ err j

lemma decay_pos (j : ℕ) : 0 < decay j := by unfold decay; positivity
lemma err_pos (j : ℕ) : 0 < err j := by unfold err; positivity

lemma decay_step (j : ℕ) : decay (j+1) = decay j / 2 := by
  unfold decay
  rw [pow_succ]
  ring

lemma err_step (j : ℕ) : err (j+1) = err j * (5/14) := by
  unfold err
  rw [pow_succ]
  ring

/-- This is the paper's numerical inequality at j+1 ≥ 129. -/
lemma tail_error {j : ℕ} (hj : 128 ≤ j) :
    err j + err (j+1) < 0.07 / 20 * decay (j+1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [decay, err]
  | succ j _ ih =>
    rw [err_step (j+1), decay_step (j+1)]
    rw [err_step j] at ih ⊢
    linarith [err_pos j]

lemma tiny_error {j : ℕ} (hj : 129 ≤ j) :
    15 * decay j + err j < margin := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [decay, err, margin]
  | succ j _ ih =>
    rw [err_step,decay_step]
    linarith [err_pos j,decay_pos j]

lemma tail_step {j : ℕ} (hj : 128 ≤ j) {A B z x y : ℝ} (hb : 1/20 < B)
    (hz : 0.07 < z)
    (hx : |x - (A + decay j * B * z)| ≤ err j)
    (hy : |y - (A + decay (j+1) * B * z)| ≤ err (j+1)) : y < x := by
  have h₁ : 0.07 / 20 < B*z := by
    nlinarith
  have h₂ := (tail_error hj).trans (mul_lt_mul_of_pos_right h₁ (decay_pos _))
  have he : decay j = 2*decay (j+1) := by rw [decay_step]; ring
  have h₃ := congrArg (fun w => w * B * z) he
  dsimp only at h₃
  linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]

lemma tail_signs (tail : TailExpansion) {m j : ℕ} (hm : Cutoff m) (hj : 128 ≤ j) :
    U m (j+1) 1 (lo m) < U m j 1 (lo m) ∧
    U m j 1 (hi m) < U m (j+1) 1 (hi m) := by
  obtain ⟨A,B,X,hB,_,hX,h⟩ := tail m hm
  have hsh : 0.73 ≤ lo m ∧ lo m ≤ 4.65 ∧ 0.73 ≤ hi m ∧ hi m ≤ 4.65 ∧
      0.07 < X - lo m ∧ 0.07 < hi m - X := by
    rcases hm with rfl|rfl|rfl <;>
      norm_num [Xrange, lo, hi] at hX ⊢ <;> constructor <;> linarith
  obtain ⟨hl₁,hl₂,hh₁,hh₂,hxl,hxh⟩ := hsh
  refine ⟨tail_step hj hB hxl (h _ hl₁ hl₂ _ hj) (h _ hl₁ hl₂ _ (by omega)), ?_⟩
  have hh (i : ℕ) (hi' : 128 ≤ i) :
      |(-U m i 1 (hi m)) - (-A + decay i * B * (hi m-X))| ≤ err i := by
    rw [show (-U m i 1 (hi m)) - (-A + decay i * B * (hi m-X)) =
      -(U m i 1 (hi m) - (A + decay i * B * (X-hi m))) by ring, abs_neg]
    exact h _ hh₁ hh₂ _ hi'
  exact neg_lt_neg_iff.mp (tail_step hj hB hxh (hh _ hj) (hh _ (by omega)))

lemma tail_close (tail : TailExpansion) {j : ℕ} (hj : 129 ≤ j)
    {h : ℝ} (hl : 0.73 ≤ h) (hu : h ≤ 4.65) :
    |U 3 j 1 h - 1/2| < margin := by
  obtain ⟨A,B,X,hB,h3,hX,H⟩ := tail 3 (Or.inl rfl)
  obtain ⟨rfl,hB'⟩ := h3 rfl
  have hX' := hX.1 rfl
  have hi := abs_le.mp (H h hl hu j (by omega))
  have h1 : -15 < B*(X-h) := by nlinarith
  have h2 : B*(X-h) < 15 := by nlinarith
  have p1 := mul_lt_mul_of_pos_left h1 (decay_pos j)
  have p2 := mul_lt_mul_of_pos_left h2 (decay_pos j)
  rw [abs_lt]
  constructor <;> linarith [tiny_error hj]

end Whole.Small
end ModuleSmallTail

/-! ## Small -/
section ModuleSmall
/-! Completion of Lemma 6 from the analytic coefficient estimate and the
finite comparisons in certify.py. The only two inputs are TailExpansion
and FiniteSigns, both explicit propositions. -/

namespace Whole.Small

/-- The exact finite tests: each long row needs adjacent signs. The first
eight rows need comparisons to all relevant ranks and to the limiting mass. -/
structure FiniteSigns : Prop where
  adjacent : ∀ m, Cutoff m → ∀ j : ℕ, first m ≤ j → j < 128 →
    U m (j+1) 1 (lo m) < U m j 1 (lo m) ∧ U m j 1 (hi m) < U m (j+1) 1 (hi m)
  short : ∀ ℓ : ℕ, ℓ < 8 →
    1/2 + margin < U 3 (ℓ+1) 1 (initial ℓ) ∧
    U 3 ℓ 1 (initial ℓ + 0.69) < 1/2 - margin ∧
    (∀ j : ℕ, ℓ+1 < j → j ≤ 128 → U 3 j 1 (initial ℓ) < U 3 (ℓ+1) 1 (initial ℓ)) ∧
    (∀ j : ℕ, ℓ < j → j ≤ 128 →
      U 3 ℓ 1 (initial ℓ + 0.69) < U 3 j 1 (initial ℓ + 0.69))

variable {r m ℓ : ℕ}

lemma cutoff (hr : r.Prime) (hm : m.Prime) (hrm : r < m) (small : m < 11) :
    Cutoff m := by
  have hl : 3 ≤ m := by have := hr.two_le; omega
  unfold Cutoff
  interval_cases m <;> revert hm <;> decide

lemma widths (hr : r.Prime) (hm : Cutoff m)
    (hnext : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    0 < lo m ∧ lo m < hi m ∧ hi m < lo m + Real.log r := by
  have h2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases hm with rfl|rfl|rfl
  · have h := Real.log_le_log (show (0:ℝ)<2 by norm_num)
      (show (2:ℝ) ≤ r by exact_mod_cast hr.two_le)
    norm_num [lo,hi]
    linarith
  · have hr3 : 3 ≤ r := by
      by_contra! h
      have := hnext 3 (by decide) h
      omega
    have h := Real.log_le_log (show (0:ℝ)<3 by norm_num)
      (show (3:ℝ) ≤ r by exact_mod_cast hr3)
    have he : Real.log 3 = Real.log 2 + Real.log (1+1/2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num [lo,hi]
    linarith [Large.log_lower (show (0:ℝ) < 1/2 by norm_num)]
  · have hr5 : 5 ≤ r := by
      by_contra! h
      have := hnext 5 (by decide) h
      omega
    have h := Real.log_le_log (show (0:ℝ)<5 by norm_num)
      (show (5:ℝ) ≤ r by exact_mod_cast hr5)
    have he : Real.log 5 = 2*Real.log 2 + Real.log (1+1/4) := by
      rw [show (2:ℝ)*Real.log 2 = Real.log (2^2) by rw [Real.log_pow]; norm_num,
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num [lo,hi]
    linarith [Large.log_lower (show (0:ℝ) < 1/4 by norm_num)]

lemma chain_lt {f : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (h : ∀ i, a ≤ i → f (i+1) < f i) : f b < f a := by
  induction b, hab using Nat.le_induction with
  | base => exact h _ le_rfl
  | succ i hi ih => exact (h _ (by omega)).trans ih

lemma long_rows (tail : TailExpansion) (finite : FiniteSigns) (hm : Cutoff m)
    (hℓ : first m ≤ ℓ) (k : ℕ) (hk : ℓ+1 < k) :
    U m k 1 (lo m) < U m (ℓ+1) 1 (lo m) ∧ U m ℓ 1 (hi m) < U m (k-1) 1 (hi m) := by
  have adj (j : ℕ) (hj : ℓ ≤ j) :
      U m (j+1) 1 (lo m) < U m j 1 (lo m) ∧ U m j 1 (hi m) < U m (j+1) 1 (hi m) := by
    rcases lt_or_ge j 128 with h|h
    · exact finite.adjacent m hm j (hℓ.trans hj) h
    · exact tail_signs tail hm h
  constructor
  · exact chain_lt (f := fun i => U m i 1 (lo m)) hk (fun i hi' => (adj i (by omega)).1)
  · exact neg_lt_neg_iff.mp (chain_lt (f := fun i => -U m i 1 (hi m))
      (show ℓ < k-1 by omega) (fun i hi' => neg_lt_neg (adj i hi').2))

lemma initial_bounds (hℓ : ℓ < 8) : 0.73 ≤ initial ℓ ∧ initial ℓ + 0.69 ≤ 4.65 := by
  interval_cases ℓ <;> norm_num [initial]

lemma short_rows (tail : TailExpansion) (finite : FiniteSigns)
    (hℓ : ℓ < 8) (k : ℕ) (hk : ℓ+1 < k) :
    U 3 k 1 (initial ℓ) < U 3 (ℓ+1) 1 (initial ℓ) ∧
    U 3 ℓ 1 (initial ℓ + 0.69) < U 3 (k-1) 1 (initial ℓ + 0.69) := by
  obtain ⟨hl,hh,fl,fh⟩ := finite.short ℓ hℓ
  obtain ⟨hmin,hmax⟩ := initial_bounds hℓ
  constructor
  · rcases le_or_gt k 128 with h|h
    · exact fl k hk h
    · have hx := tail_close tail h hmin (by linarith)
      linarith [(abs_lt.mp hx).2]
  · rcases le_or_gt (k-1) 128 with h|h
    · exact fh (k-1) (by omega) h
    · have hx := tail_close tail h (by linarith) hmax
      linarith [(abs_lt.mp hx).1]

theorem interval (tail : TailExpansion) (finite : FiniteSigns)
    (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (hnext : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (small : m < 11) (ℓ : ℕ) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + Real.log r ∧
      ∀ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi := by
  have hm' := cutoff hr hm hrm small
  obtain ⟨hl,hh,hw⟩ := widths hr hm' hnext
  rcases le_or_gt (first m) ℓ with hℓ|hℓ
  · exact ⟨_,_,hl,hh,hw,long_rows tail finite hm' hℓ⟩
  have h3 : m = 3 := by
    by_contra hn
    simp [first,hn] at hℓ
  subst m
  norm_num [first] at hℓ
  norm_num [hi,lo] at hw
  refine ⟨initial ℓ,initial ℓ + 0.69,?_,by linarith,by linarith,short_rows tail finite hℓ⟩
  linarith [(initial_bounds hℓ).1]

end Whole.Small
end ModuleSmall

/-! ## WholeLayers -/
section ModuleWholeLayers
/-! Theorem 1 of the note with the outstanding analytic and finite estimates explicit. -/
namespace Whole

structure Estimates : Prop where
  rosser : Large.Rosser
  repeat_bound : Large.FiniteRepeat
  discrepancy : ∀ m : ℕ, m.Prime → 11 ≤ m → Large.FiniteDisc m (Large.delta m)
  expansion : Small.TailExpansion
  small_signs : Small.FiniteSigns

theorem brackets (e : Estimates) : Brackets := by
  intro r m ℓ hr hm hrm prev
  by_cases h : 11 ≤ m
  · obtain ⟨L,H,hl,hg,hw,hk⟩ := Large.full_interval (Large.rs_of_rosser e.rosser)
      e.repeat_bound hm h (e.discrepancy m hm h) hr hrm prev
    exact ⟨L,H,hl,hg,hw,hk ℓ⟩
  exact Small.interval e.expansion e.small_signs hr hm hrm prev (by omega) ℓ

theorem theorem_one (e : Estimates) {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) : Main s h hs :=
  main_of_comparison hs hh (comparison_of_brackets hs.le (brackets e))

end Whole
end ModuleWholeLayers

/-! ## SlicesExact -/
section ModuleSlicesExact
/-! Companion statements for the original parent-condition bookkeeping.
The mass comparisons in SlicesChanges already cancel the internal ranks.
These statements verify the unsimplified ranges as well. -/

namespace Whole.Last

variable {I : Set ℕ} {r m d ℓ k t x j a N : ℕ}

theorem Gap.smooth (g : Gap I r m d ℓ k) (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) :
    p < m := by
  obtain ⟨a,ha⟩ := hpd
  by_contra! hmp
  have hx := rough_pow g.hm ℓ
  have h := g.base hp ha (rough_mul hp hmp hx) g.gap
  have h' : r*d*m^ℓ ∈ I := by
    rw [ha]
    convert h using 1
    ac_rfl
  exact lt_irrefl ℓ ((g.upper hx).mp h')

lemma upper_parent_bound (g : Gap I r m d ℓ k) (hi : IdealOK I) (sh : Shift I)
    (hx : x ∈ rough m j) (hj : j ≤ k) : d*x ∈ parents I := by
  rcases hj.eq_or_lt with e|e
  · refine ⟨mul_ne_zero g.hd hx.1.1,?_⟩
    intro p a hp he
    have hd : p ∣ d*x := ⟨a,he⟩
    rcases hp.dvd_mul.mp hd with hd|hd
    · obtain ⟨b,hb⟩ := hd
      have ha : a = b*x := Nat.mul_left_cancel hp.pos (by rw [← he,hb,mul_assoc])
      rw [ha]
      have hgap := g.gap
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨q,y,hq,hq',rfl,hy⟩ := rough_split hx
        have h := g.base hp hb hy (by omega)
        rw [mul_assoc] at h
        rw [mul_left_comm]
        exact sh g.hr hq (lt_of_lt_of_le g.lt hq') h
    obtain ⟨b,hb⟩ := hd
    have ha : a = d*b := Nat.mul_left_cancel hp.pos (by rw [← he,hb,mul_left_comm])
    rw [ha]
    have hn : b ≠ 0 := right_ne_zero_of_mul (hb ▸ hx.1.1 : p*b ≠ 0)
    have hr := hx.1.2
    rw [hb,rank_prime hp hn] at hr
    have hb' : b ∈ rough m (rank b) := ⟨⟨hn,rfl⟩,fun q hq h => hx.2 q hq (by
      rw [hb]; exact dvd_trans h (Nat.dvd_mul_left ..))⟩
    exact (g.lower hb').mpr (by omega)
  exact parent_of_down hi ((g.lower hx).mpr e)

theorem lost_parents (g : Gap I r m d ℓ k) (hi : IdealOK I) (sh : Shift I)
    (ht : ℓ < t) (ht' : t < k) :
    parents I \ parents (del I m d t) =
      {n | ∃ x j : ℕ, x ∈ rough m j ∧ t < j ∧ j ≤ k ∧ d*x = n} := by
  ext n
  constructor
  · rintro ⟨hn,hn'⟩
    by_cases h : n ∈ I
    · have hd : ∃ x j : ℕ, x ∈ rough m j ∧ t ≤ j ∧ d*x = n := by
        by_contra e
        exact hn' (parent_of_down (del_ok g hi sh ht) ⟨h,e⟩)
      obtain ⟨x,j,hx,hj,rfl⟩ := hd
      have hj' : t < j := by
        rcases hj.eq_or_lt with e|e
        · subst j
          exact (hn' (del_new g hi ht' ⟨x,hx,rfl⟩).1.1).elim
        exact e
      exact ⟨x,j,hx,hj',((g.lower hx).mp h).le,rfl⟩
    obtain ⟨x,hx,he⟩ := del_old g sh ht (a := n) ⟨⟨hn,h⟩,fun hm => hn' hm.1⟩
    exact ⟨x,k,hx,ht',le_rfl,he⟩
  rintro ⟨x,j,hx,hj,hjk,rfl⟩
  refine ⟨upper_parent_bound g hi sh hx hjk,?_⟩
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨p,b,hp,_,rfl,hb⟩ := rough_split hx
    intro h
    exact (h.2 p (d*b) hp (mul_left_comm ..)).2 ⟨b,j,hb,by omega,rfl⟩

theorem gained_parents (g : Gap I r m d ℓ k) (ht : t < k) (hx : x ∈ rough m j)
    (hℓ : ℓ < j) (hj : j ≤ t) :
    r*d*x ∈ parents (add I m (r*d) t) \ parents I :=
  ⟨add_parent g ht hx hj, fun h => hℓ.not_ge (old_parent_bound g hx h)⟩

def Band (I : Set ℕ) (a N : ℕ) : Prop :=
  (∀ n : ℕ, n ≠ 0 → rank n < a → n ∈ I) ∧ ∀ n ∈ I, rank n < N

theorem band_preserved (g : Gap I r m d ℓ k) (h : Band I a N) (ht : ℓ < t) (ht' : t < k) :
    Band (del I m d t) a N ∧ Band (add I m (r*d) t) a N := by
  have low : a ≤ rank d + 1 + ℓ := by
    by_contra! e
    have hx := rough_pow g.hm ℓ
    have hd := mul_ne_zero g.hr.ne_zero g.hd
    have hm := h.1 _ (mul_ne_zero hd hx.1.1) (by
      rw [rank_mul hd hx.1.1, rank_prime g.hr g.hd, hx.1.2]
      exact e)
    exact lt_irrefl ℓ ((g.upper hx).mp hm)
  have high : rank d + t < N := by
    have hx := rough_pow g.hm t
    have hd := h.2 _ ((g.lower hx).mpr ht')
    rwa [rank_mul g.hd hx.1.1,hx.1.2] at hd
  refine ⟨⟨?_,fun n hn => h.2 n hn.1⟩,⟨fun n h0 hr => Or.inl (h.1 n h0 hr),?_⟩⟩
  · intro n h0 hr
    refine ⟨h.1 n h0 hr,?_⟩
    rintro ⟨x,j,hx,hj,rfl⟩
    rw [rank_mul g.hd hx.1.1,hx.1.2] at hr
    omega
  rintro n (hn|⟨x,j,hx,hj,rfl⟩)
  · exact h.2 n hn
  rw [rank_mul (mul_ne_zero g.hr.ne_zero g.hd) hx.1.1, rank_prime g.hr g.hd,hx.1.2]
  omega

end Whole.Last
end ModuleSlicesExact

/-! ## Unconditional -/
section ModuleUnconditional
open Set
namespace Whole
open Transport
variable {m i j k : ℕ} {s h : ℝ}

/-- Removing small primes can only decrease adjacent mass ratios. -/
lemma ratio_step_prime (hs : 1 < s) (m j : ℕ) :
    P (m+1) s (j+1) / P (m+1) s j ≤ P m s (j+1) / P m s j := by
  by_cases hm : m.Prime
  · rw [P_head hm hs]
    have hp := (prime_pow_unit hs hm).1
    have hpos : 0 < geo ((m:ℝ)^(-s)) (P (m+1) s) j := by
      rw [← P_head hm hs]
      exact P_pos hs _
    rw [div_le_div_iff₀ (P_pos hs _) hpos]
    cases j with
    | zero =>
      simp only [geo]
      nlinarith [mul_pos (mul_pos hp (P_pos (m := m+1) hs 0)) (P_pos (m := m+1) hs 0)]
    | succ j =>
      have h' := sub_pos.mp ((mul_pos (mul_pos (pow_pos hp (j+1)) (P_pos (m := m+1) hs 0))
        (P_pos (m := m+1) hs (j+1))).trans_le
        (geo_det hp (P_limit (m := m+1) hs).lc (j+1) j le_rfl))
      have hr := mul_lt_mul_of_pos_left h' hp
      simp only [geo] at hr ⊢
      linarith
  have eq : P (m+1) s = P m s := by
    funext n
    have he : rough (m+1) n = rough m n := by
      ext a
      refine ⟨fun h => ⟨h.1,fun p hp d => (Nat.le_succ m).trans (h.2 p hp d)⟩,
        fun h => ⟨h.1,fun p hp d => ?_⟩⟩
      have ne : m ≠ p := fun e => hm (e.symm ▸ hp)
      exact lt_of_le_of_ne (h.2 p hp d) ne
    rw [P,P,he]
  rw [eq]

theorem ratio_cutoff (hs : 1 < s) (j : ℕ) :
    Antitone (fun m => P m s (j+1) / P m s j) :=
  antitone_nat_of_succ_le (fun m => ratio_step_prime hs m j)

lemma after_ratio (hs : 1 < s) (hi : i.Prime) (hh : 0 ≤ h) (hm : m ≤ i)
    (hd : P m s 2 ≤ P m s 1) (hj : 1 ≤ j) (hk : j < k) :
    U i k s h < U i j s h := by
  have hr : P i s 2 / P i s 1 ≤ 1 :=
    (ratio_cutoff hs 1 hm).trans ((div_le_one (P_pos hs _)).mpr hd)
  have step (n : ℕ) (hn : 1 ≤ n) : U i (n+1) s h < U i n s h := by
    have ht := (pure_strict hi hs).antitone hn
    have he := (div_le_one (P_pos hs n)).mp (ht.trans hr)
    rw [Nat.add_comm]
    exact strict_later hi (by decide) hs hh (Or.inr hn) (by rw [Nat.add_comm]; exact he)
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = j
    · subst k; exact step _ hj
    exact (step k (by omega)).trans (ih (by omega))

theorem odd_criterion (hs : 1 < s) (hh : 0 ≤ h)
    (ho : P 3 s 2 ≤ P 3 s 1) : Main s h hs := by
  apply main_of_comparison hs hh
  intro r m ℓ k y hr hm hrm _ hk hy hle
  have h3 : 3 ≤ m := by have := hr.two_le; omega
  exact False.elim ((after_ratio hs hm hy h3 ho (Nat.succ_pos ℓ) hk).not_ge hle)

theorem primes_criterion (hs : 1 < s) (hh : 0 ≤ h)
    (hp : P 2 s 2 ≤ P 2 s 1) :
    ∀ A, Wins (wt s h) A ↔ A = layer 1 := by
  have ho := (div_le_one (P_pos (m := 3) hs 1)).mp
    ((ratio_cutoff hs 1 (show 2 ≤ 3 by decide)).trans ((div_le_one (P_pos hs _)).mpr hp))
  obtain ⟨⟨j,hj,hj',hw⟩,hall⟩ := odd_criterion hs hh ho
  have hc : J s hs ≤ 1 := (first_cut hs).2 (show Cut s 1 from ⟨le_rfl,hp⟩)
  intro A
  refine ⟨fun ha => ?_,?_⟩
  · obtain ⟨k,hk,hk',rfl,_⟩ := (hall A).mp ha
    rw [show k = 1 by omega]
  rintro rfl
  rwa [show (1:ℕ) = j by omega]

theorem primes_for_two (hs : 2 ≤ s) (hh : 0 ≤ h) :
    ∀ A, Wins (wt s h) A ↔ A = layer 1 := by
  have hs' : 1 < s := by linarith
  apply primes_criterion hs' hh
  have h := (pure_strict Nat.prime_two hs').antitone (show 0 ≤ 1 by decide)
  simp only [P_zero,div_one] at h
  exact (div_le_one (P_pos hs' _)).mp (h.trans (P_first_le_one 2 hs))
end Whole
end ModuleUnconditional

/-! ## LargeRS -/
section ModuleLargeRS
/-! Endpoint conventions in the Rosser--Schoenfeld partial summation bound. -/
open Real Set Filter Topology
namespace Whole.Large

/-- The sum on the open-closed interval of log-primes (u,v], with v ≤ log N. -/
def window (u v : ℝ) (N : ℕ) :=
  ∑ p ∈ Finset.range (N+1),
    if p.Prime ∧ u < log p ∧ log p ≤ v then log p / p else 0

/-- The partial summation bound of Lemma 5, using its full range u ≥ log 286.
In the manuscript the displayed inequality is specialized to u ≥ log 317. -/
def PartialSummation : Prop := ∀ (u v : ℝ) (N : ℕ),
  log 286 ≤ u → u ≤ v → v ≤ log N → |window u v N - (v-u)| ≤ 1/u

private theorem log_nat_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    log a ≤ log b := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private theorem log_gap {p : ℕ} (hp : 2 ≤ p) :
    log ((p-1:ℕ):ℝ) < log p :=
  Real.log_lt_log (by exact_mod_cast (show 0 < p-1 by omega))
    (by exact_mod_cast (show p-1 < p by omega))

private theorem window_right {a p : ℕ} {u : ℝ} (ha : 317 ≤ a)
    (hl : log ((a-1:ℕ):ℝ) < u) (hu : u < log a) :
    window u (log p) p = cum (raw a) (p+1) := by
  unfold window cum
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hip : i ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases h : i.Prime
  · by_cases he : a ≤ i
    · have hh := hu.trans_le (log_nat_mono (by omega) he)
      exact (if_pos ⟨h,hh,log_nat_mono h.pos hip⟩).trans (if_pos ⟨h,he⟩).symm
    · have hh := (log_nat_mono h.pos (show i ≤ a-1 by omega)).trans_lt hl
      simp [raw,h,he,hh.not_gt]
  · simp [raw,h]

private theorem window_left {a p : ℕ} {v : ℝ} (ha : 317 ≤ a)
    (hl : log ((p-1:ℕ):ℝ) < v) (hu : v < log p) :
    window (log a) v p = cum (raw (a+1)) p := by
  unfold window cum
  rw [Finset.sum_range_succ,if_neg (fun he => hu.not_ge he.2.2),add_zero]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hip : i < p := Finset.mem_range.mp hi
  by_cases h : i.Prime
  · have hh := (log_nat_mono h.pos (show i ≤ p-1 by omega)).trans_lt hl
    by_cases he : a < i
    · have h1 : log a < log i := Real.log_lt_log
        (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast he)
      exact (if_pos ⟨h,h1,hh.le⟩).trans (if_pos ⟨h,he⟩).symm
    · have h1 := log_nat_mono h.pos (le_of_not_gt he)
      simp [raw,h,he,h1.not_gt]
  · simp [raw,h]

theorem discrete_of_partial (rs : PartialSummation) : RS := by
  intro a p ha hap hp
  have h286 : log 286 ≤ log ((a-1:ℕ):ℝ) := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 286 ≤ a-1 by omega))
  have hlog := log_gap (p:=a) (by omega)
  have hapos : 0 < log a :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hle := log_nat_mono (by omega : 0 < a) hap
  constructor
  · rcases hap.eq_or_lt with rfl|hlt
    · have h0 : 0 ≤ cum (raw (a+1)) a := Finset.sum_nonneg (fun i _ => raw_nn _ _)
      linarith [show 0 < 1/log a by positivity]
    have hi : Tendsto (fun v : ℝ => v) (𝓝[<] (log p)) (𝓝 (log p)) := nhdsWithin_le_nhds
    have ht : Tendsto (fun v => v-log a-1/log a) (𝓝[<] (log p))
        (𝓝 (log p-log a-1/log a)) :=
      (hi.sub
        tendsto_const_nhds).sub tendsto_const_nhds
    apply le_of_tendsto ht
    have he : ∀ᶠ v in 𝓝[<] (log p), log ((p-1:ℕ):ℝ) < v :=
      nhdsWithin_le_nhds (lt_mem_nhds (log_gap (by omega)))
    filter_upwards [he, self_mem_nhdsWithin] with v hv hv'
    have hvl : v < log p := hv'
    have h1 := log_nat_mono (by omega : 0 < a) (show a ≤ p-1 by omega)
    have h2 := rs (log a) v p (h286.trans hlog.le) (h1.trans hv.le) hvl.le
    rw [window_left ha hv hvl] at h2
    linarith [(abs_le.mp h2).1]
  · have hi : Tendsto (fun u : ℝ => u) (𝓝[<] (log a)) (𝓝 (log a)) :=
      nhdsWithin_le_nhds
    have ht : Tendsto (fun u => log p - u + 1/u) (𝓝[<] (log a))
        (𝓝 (log p-log a + 1/log a)) :=
      (tendsto_const_nhds.sub hi).add (tendsto_const_nhds.div hi hapos.ne')
    apply ge_of_tendsto ht
    have he : ∀ᶠ u in 𝓝[<] (log a), log ((a-1:ℕ):ℝ) < u :=
      nhdsWithin_le_nhds (lt_mem_nhds hlog)
    filter_upwards [he, self_mem_nhdsWithin] with u hu hu'
    have hul : u < log a := hu'
    have h2 := rs u (log p) p (h286.trans hu.le) (hul.le.trans hle) le_rfl
    rw [window_right ha hu hul] at h2
    linarith [(abs_le.mp h2).2]

end Whole.Large
end ModuleLargeRS

/-! ## LargeQuery -/
section ModuleLargeQuery
namespace Whole.Large

theorem lemma5 (ros : Rosser) (fr : FiniteRepeat)
    {m r : ℕ} (hm : m.Prime) (h : 11 ≤ m) (fd : FiniteDisc m (delta m))
    (hr : r.Prime) (hrm : r < m) (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    (2*(1+delta m)-1.465)*Real.log m < Real.log r ∧
    ∀ j : ℕ,
      U m (j+1) 1 (1.465 * Real.log m) < U m j 1 (1.465 * Real.log m) ∧
      U m j 1 (2*(1+delta m)*Real.log m) < U m (j+1) 1 (2*(1+delta m)*Real.log m) := by
  have rs := rs_of_rosser ros
  refine ⟨?_,signs rs fr hm h fd⟩
  rw [sub_mul]
  exact width hm hr (finite_width hm h prev) (bertrand rs hr hm hrm prev)

end Whole.Large
end ModuleLargeQuery

end
