import Quadrature
import LogZeta

/-! ## GridRecurrence -/
section PartGridRecurrence
noncomputable section
namespace Whole.Grid
open Transport Finset Set

theorem geometric (f : ℕ → ℝ) (x : ℝ) (j : ℕ) :
    x * part f x (j+1) = ∑ a ∈ range (j+1), x^(a+1) * f (j-a) := by
  induction j with
  | zero => simp [part,geo]
  | succ j ih =>
    simp only [part] at ih ⊢
    rw [geo, sum_range_succ', mul_add,ih,mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_add, pow_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [pow_succ x (a+1)]
    ring

variable {s : ℝ} {m : ℕ}

lemma dilation (hs : 1 < s) (j : ℕ) : 1 < (↑(j+1:ℕ):ℝ)*s :=
  hs.trans_le (le_mul_of_one_le_left (one_pos.trans hs).le (by exact_mod_cast Nat.succ_pos j))

lemma power_sums (hm : m.Prime) (hs : 1 < s) (a : ℕ) :
    HasSum (fun p : Qp m => X m s p ^ (a+1)) (P m ((↑(a+1:ℕ):ℝ)*s) 1) := by
  have h := (pure_euler hm (dilation hs a)).euler 1
  simp only [part,geo,P_zero,Nat.cast_one,one_mul,mul_one] at h
  refine h.congr_fun fun p => ?_
  rw [X,X,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem recurrence (hm : m.Prime) (hs : 1 < s) (j : ℕ) :
    (↑(j+1:ℕ):ℝ) * P m s (j+1) =
      ∑ a ∈ range (j+1), P m (↑(a+1:ℕ)*s) 1 * P m s (j-a) := by
  have h := (pure_euler hm hs).euler (j+1)
  refine h.unique ?_
  have he := hasSum_sum (s:=range (j+1))
    (fun a _ => (power_sums hm hs a).mul_right (P m s (j-a)))
  exact he.congr_fun fun p => geometric _ _ j

lemma prime_rank (p : ℕ) : p ∈ rough 2 1 ↔ p.Prime := by
  constructor
  · intro h
    obtain ⟨q,d,hq,he,hd⟩ := Last.split_rank h.1
    rwa [he,Last.one_of_rank hd,mul_one]
  exact fun hp => ⟨⟨hp.ne_zero,by simp [rank, Nat.primeFactorsList_prime hp]⟩,fun _ hq _ => hq.two_le⟩

def excluded (m : ℕ) (s : ℝ) : ℝ :=
  ∑ p ∈ range m, if p.Prime then (p:ℝ)^(-s) else 0

theorem delete (m : ℕ) (hs : 1 < s) :
    P m s 1 = P 2 s 1 - excluded m s := by
  suffices P 2 s 1 - P m s 1 = excluded m s by linarith
  have he (p : ℕ) : p ∈ rough m 1 ↔ p.Prime ∧ m ≤ p := by
    constructor
    · intro e
      have hp := (prime_rank p).mp ⟨e.1,fun _ hq _ => hq.two_le⟩
      exact ⟨hp,e.2 p hp dvd_rfl⟩
    rintro ⟨hp,hl⟩
    refine ⟨((prime_rank p).mpr hp).1,fun q hq hd => ?_⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
  have h := (raw_sum 2 1 hs).sub (raw_sum m 1 hs)
  rw [← h.tsum_eq,tsum_eq_sum (s:=range m)]
  · apply sum_congr rfl
    intro p hp
    have hl := (mem_range.mp hp).not_ge
    by_cases hq : p.Prime <;> simp [raw,indicator,he,prime_rank,hq,hl]
  · intro p hp
    have hl := le_of_not_gt (mt mem_range.mpr hp)
    simp [raw,indicator,he,prime_rank,hl]


/-- Exponential of the series ∑ q(a) z^(a+1)/(a+1), coefficient by coefficient. -/
def series (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 1
  | j+1 => (∑ a ∈ range (j+1), q a * series q (j-a)) / (↑(j+1:ℕ):ℝ)
termination_by n
decreasing_by omega

lemma series_bounds (n : ℕ) {p q : ℕ → ℝ}
    (hp : ∀ a < n, 0 ≤ p a) (hq : ∀ a < n, p a ≤ q a) :
    0 ≤ series p n ∧ series p n ≤ series q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [series]
    | succ j =>
      rw [series]
      conv_rhs => rw [series]
      have h (a : ℕ) := ih (j-a) (by omega)
        (fun k hk => hp _ (by omega)) (fun k hk => hq _ (by omega))
      constructor
      · exact div_nonneg (sum_nonneg (fun a ha =>
          mul_nonneg (hp _ (mem_range.mp ha)) (h a).1)) (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun a ha => mul_le_mul (hq _ (mem_range.mp ha)) (h a).2
        (h a).1 ((hp _ (mem_range.mp ha)).trans (hq _ (mem_range.mp ha)))

def allPowers (m : ℕ) (s : ℝ) (a : ℕ) : ℝ := P m (↑(a+1:ℕ)*s) 1

theorem series_eq (hm : m.Prime) (hs : 1 < s) (n : ℕ) :
    series (allPowers m s) n = P m s n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [P_zero,series]
    | succ j =>
      rw [series,div_eq_iff (by positivity), mul_comm (P m s (j+1)),recurrence hm hs]
      exact sum_congr rfl fun a _ => congrArg (allPowers m s a * ·) (ih _ (by omega))

end Whole.Grid
end
end PartGridRecurrence

/-! ## GridArithmetic -/
section PartGridArithmetic
/-! The real inequalities tested in grid_bounds.py. They involve finite sums,
powers, exponentials and log zeta. No prime sums or layer populations occur. -/
noncomputable section
namespace Whole.Grid
open Small

def radius : ℝ := 3/2^224
def model (m : ℕ) (t e : ℝ) (a : ℕ) :=
  max 0 (mobSum (a+1) t - excluded m (↑(a+1:ℕ)*(1+t)) + e)
def value (m : ℕ) (h e : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ window, elem h i * series (model m (time i) e) j

lemma clipped_power (m : ℕ) {t : ℝ} (ht : 0 < t) (a : ℕ) :
    model m t (-radius) a ≤ allPowers m (1+t) a ∧
    allPowers m (1+t) a ≤ model m t radius a := by
  have h := dilation (lt_add_of_pos_right 1 ht) a
  obtain ⟨hl,hu⟩ := abs_le.mp (mob_error (Nat.succ_pos a) ht)
  have hp := (P_pos (m:=m) h 1).le
  unfold model allPowers
  constructor
  · refine max_le hp ?_
    rw [delete m h,radius]
    linarith only [hl]
  · refine le_trans ?_ (le_max_right ..)
    rw [delete m h,radius]
    linarith only [hu]

theorem grid_bracket {m : ℕ} (hm : m.Prime) (h : ℝ) (j : ℕ) :
    value m h (-radius) j ≤ grid m j h ∧ grid m j h ≤ value m h radius j := by
  have bounds (i : ℤ) :
      series (model m (time i) (-radius)) j ≤ P m (1+time i) j ∧
      P m (1+time i) j ≤ series (model m (time i) radius) j := by
    have hi := lt_add_of_pos_right 1 (pos_time i)
    rw [← series_eq hm hi]
    exact ⟨(series_bounds j (fun _ _ => le_max_left ..)
      (fun a _ => (clipped_power m (pos_time i) a).1)).2,
      (series_bounds j (fun a _ => (P_pos (dilation hi a) 1).le)
        (fun a _ => (clipped_power m (pos_time i) a).2)).2⟩
  exact ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bounds i).1 (pos_elem h i).le),
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bounds i).2 (pos_elem h i).le)⟩

def Certified (m : ℕ) (h : ℝ) (j c : ℕ) : Prop :=
  (c:ℝ) - 1 ≤ scale * value m h (-radius) j ∧
  (scale:ℝ) * value m h radius j ≤ (c:ℝ) + 1

def RangeRow (m i : ℕ) (l u : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 128 → Certified m l j (L i j) ∧ Certified m u j (H i j)

structure Arithmetic : Prop where
  short : ∀ i : ℕ, i < 8 → RangeRow 3 i (initial i) (initial i + 0.69)
  long : ∀ m : ℕ, Cutoff m → RangeRow m (band m) (lo m) (hi m)

lemma Certified.bound {m j c : ℕ} {h : ℝ} (hc : Certified m h j c) (hm : m.Prime) :
    |(scale:ℝ)*grid m j h - (c:ℝ)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := grid_bracket hm h j
  have hp : 0 ≤ (scale:ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,
    mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hu hp]

theorem evaluations (ha : Arithmetic) : Evaluations := by
  constructor
  · intro i hi j hj
    obtain ⟨hl,hu⟩ := ha.short i hi j hj
    exact ⟨hl.bound Nat.prime_three, hu.bound Nat.prime_three⟩
  · intro m hm j hj
    have hp : m.Prime := by rcases hm with rfl|rfl|rfl <;> decide
    obtain ⟨hl,hu⟩ := ha.long m hm j hj
    exact ⟨hl.bound hp,hu.bound hp⟩

end Whole.Grid
end
end PartGridArithmetic
