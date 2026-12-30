module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

def wt (k n : ℕ) : ℝ := (n : ℝ) ^ (-(k : ℝ)⁻¹)
def beta (k : ℕ) : ℝ := 1 - (k : ℝ)⁻¹

lemma bins (n l : ℕ) (hn : 0 < n) (hl : 0 < l) :
    ∃ f : ℕ → ℕ, (∏ i ∈ range l, f i) = n ∧ (∀ i ∈ range l, 0 < f i) ∧
      ∀ i ∈ range l, ∀ j ∈ range l, ∀ q : ℕ, 1 < q → q ∣ f i → f i ≤ q * f j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · refine ⟨fun _ => 1, by simp [he], by simp, ?_⟩
      intro i hi j hj q hq _
      simpa using hq.le
    let r := n.minFac
    have hr : 1 < r := (Nat.minFac_prime he).one_lt
    have hrd : r ∣ n := Nat.minFac_dvd n
    have hm := Nat.mul_div_cancel' hrd
    have hn' : 0 < n / r := Nat.div_pos (Nat.le_of_dvd hn hrd) (by omega)
    obtain ⟨f,hf,hpos,hbal⟩ := ih (n/r) (Nat.div_lt_self hn hr) hn'
    obtain ⟨u,hu,hmin⟩ := exists_min_image (range l) f (nonempty_range_iff.mpr hl.ne')
    let g (i : ℕ) := if i = u then r * f i else f i
    have hle : ∀ i, f i ≤ g i := by
      intro i; unfold g; split <;> nlinarith
    have hg : ∏ i ∈ range l, g i = n := by
      rw [← prod_erase_mul _ _ hu]
      have ha : ∏ i ∈ (range l).erase u, g i = ∏ i ∈ (range l).erase u, f i :=
        prod_congr rfl fun i hi => by simp [g,(mem_erase.mp hi).1]
      rw [ha, show g u = r * f u by simp [g], mul_left_comm,
        prod_erase_mul _ _ hu, hf, hm]
    refine ⟨g,hg,fun i hi => (hpos i hi).trans_le (hle i),?_⟩
    intro i hi j hj q hq hd
    by_cases heq : i = u
    · have hqn : q ∣ n := hg ▸ (hd.trans (dvd_prod_of_mem g hi))
      have hrq : r ≤ q := Nat.minFac_le_of_dvd hq hqn
      rw [show g i = r * f u by simp [g,heq]]
      exact Nat.mul_le_mul hrq ((hmin _ hj).trans (hle j))
    · have hgi : g i = f i := by simp [g, heq]
      rw [hgi] at hd ⊢
      exact (hbal i hi j hj q hq hd).trans (Nat.mul_le_mul_left _ (hle j))

lemma big_bin (n l : ℕ) (hn : 1 < n) (hl : 0 < l) :
    ∃ d : ℕ, 1 < d ∧ d ∣ n ∧ n ≤ d ^ l ∧
      ∀ q : ℕ, 1 < q → q ∣ d → d ^ l ≤ q ^ (l-1) * n := by
  obtain ⟨f,hf,hpos,hbal⟩ := bins n l (by omega) hl
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range l) f (nonempty_range_iff.mpr hl.ne')
  have hb : n ≤ (f i)^l := by
    calc
      n = ∏ j ∈ range l, f j := hf.symm
      _ ≤ ∏ _j ∈ range l, f i := Finset.prod_le_prod hmax
      _ = _ := by simp
  have h1 : 1 < f i := by
    by_contra! h
    exact hn.not_ge (hb.trans ((Nat.pow_le_pow_left h _).trans_eq (one_pow _)))
  refine ⟨f i,h1,hf ▸ dvd_prod_of_mem f hi,hb,?_⟩
  intro q hq hd
  rw [← hf, ← prod_erase_mul _ f hi, ← mul_assoc]
  have hcard : #((range l).erase i) = l - 1 := by rw [card_erase_of_mem hi, card_range]
  calc
    (f i)^l = (∏ _j ∈ (range l).erase i, f i) * f i := by
      rw [prod_const,hcard,← pow_succ,Nat.sub_add_cancel hl]
    _ ≤ (∏ j ∈ (range l).erase i, q * f j) * f i := by
      apply Nat.mul_le_mul_right
      exact Finset.prod_le_prod
        (fun j hj => hbal i hi j (mem_erase.mp hj).2 q hq hd)
    _ = _ := by rw [prod_mul_distrib,prod_const,hcard]

lemma pow_root {x : ℝ} {l : ℕ} (hx : 0 ≤ x) (hl : l ≠ 0) :
    (x^l) ^ (l : ℝ)⁻¹ = x := by
  rw [← Real.rpow_natCast,Real.rpow_rpow_inv hx (by exact_mod_cast hl)]

lemma bin_cost {n d l : ℕ} (hn : 1 < n) (hd : 1 < d) (hl : 0 < l)
    {q : ℕ} (hq : 1 < q) (hb : d^l ≤ q^(l-1)*n) :
    wt l n ≤ (q : ℝ) ^ beta l / d := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hh : (d:ℝ)^l ≤ (q:ℝ)^(l-1)*n := by exact_mod_cast hb
  have hx := Real.rpow_le_rpow (by positivity) hh (inv_nonneg.mpr hl'.le)
  rw [pow_root hd'.le hl.ne', Real.mul_rpow (by positivity) hn'.le,
    ← Real.rpow_natCast_mul hq'.le, Nat.cast_sub hl, Nat.cast_one,
    show ((l:ℝ)-1)*(l:ℝ)⁻¹ = beta l by unfold beta; field_simp] at hx
  unfold wt
  rw [Real.rpow_neg hn'.le, ← one_div, div_le_div_iff₀ (by positivity) hd', one_mul]
  exact hx

lemma drop_cost {n d m l : ℕ} (hn : 1 < n) (hd : 1 < d) (hm : 1 < m)
    (hl : 1 < l) (ha : n ≤ d^l) (hb : m*d ≤ n) : wt (l-1) m ≥ wt l n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hx : m ^ l ≤ n^(l-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    calc
      m ^ l * n ≤ m ^ l * d ^ l := Nat.mul_le_mul_left _ ha
      _ = (m*d) ^ l := (mul_pow _ _ _).symm
      _ ≤ n ^ l := Nat.pow_le_pow_left hb _
      _ = n^(l-1)*n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hx' : (m:ℝ)^l ≤ (n:ℝ)^(l-1) := by exact_mod_cast hx
  have hl' : 0 < (l : ℝ) := by positivity
  have hj : 0 < ((l-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < l-1)
  unfold wt
  rw [Real.rpow_neg hm'.le, Real.rpow_neg hn'.le]
  apply inv_anti₀ (by positivity)
  have hu := Real.rpow_le_rpow (by positivity) hx' (show 0 ≤ (l:ℝ)⁻¹ * ((l-1:ℕ):ℝ)⁻¹ by positivity)
  rw [Real.rpow_mul (by positivity),pow_root hm'.le (by omega), mul_comm ((l:ℝ)⁻¹),
    Real.rpow_mul (by positivity), pow_root hn'.le (by omega)] at hu
  exact hu
