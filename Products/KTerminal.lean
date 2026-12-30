module
public import Products.KGrowth
public import Products.KSmall
public import Products.KPay

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false


lemma pgap {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (hn : ¬(p-2).Prime) :
    ∀ q : ℕ, q.Prime → q < p → q ≤ p-4 := by
  intro q hq hlt
  by_cases hq2 : q = 2
  · omega
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := hq.odd_of_ne_two hq2
  have hne : q ≠ p-2 := fun h => hn (h ▸ hq)
  omega

lemma all_bound (p : ℕ) (hp : 2 ≤ p) : Bound p (C p) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hpr : p.Prime
    case neg =>
      have hp3 : 3 ≤ p := by
        by_contra! hx
        exact hpr (by rw [show p = 2 by omega]; decide)
      intro I e z he hf hz hs
      refine (ih (p-1) (by omega) (by omega) I e z he hf hz ?_).trans ?_
      · intro i hi q hq hd
        have h := hs i hi q hq hd
        have hn : q ≠ p := fun heq => hpr (heq ▸ hq)
        omega
      · exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le p 1) (by norm_num)
    by_cases hsmall : p < 11
    · interval_cases p <;> first | exact (by norm_num; exact tiny2) | exact (by norm_num; exact tiny3) |
        exact (by norm_num; exact tiny5) | exact (by norm_num; exact tiny7) |
        (exfalso; revert hpr; decide)
    have h11 : 11 ≤ p := by omega
    have h11' : (11:ℝ) ≤ p := by exact_mod_cast h11
    by_cases ht : (p-2).Prime
    · have hn : ¬(p-2-2).Prime := by
        intro hd
        have h1 : ¬ 3 ∣ p := fun h => by have := hpr.eq_one_or_self_of_dvd _ h; omega
        have h2 : ¬ 3 ∣ p-2 := fun h => by have := ht.eq_one_or_self_of_dvd _ h; omega
        have h3 : ¬ 3 ∣ p-2-2 := fun h => by have := hd.eq_one_or_self_of_dvd _ h; omega
        omega
      have gap : ∀ q : ℕ, q.Prime → q < p-2 → q ≤ p-6 := by
        intro q hq hlt
        by_cases hq2 : q = 2
        · omega
        have hne : q ≠ p-2-2 := fun heq => hn (heq ▸ hq)
        obtain ⟨a,ha⟩ := ht.odd_of_ne_two (by omega)
        obtain ⟨b,hb⟩ := hq.odd_of_ne_two hq2
        omega
      have gap' : ∀ q : ℕ, q.Prime → q < p → q ≤ p-2 := by
        intro q hq hlt
        by_cases hq2 : q = 2
        · omega
        obtain ⟨a,ha⟩ := hpr.odd_of_ne_two (by omega)
        obtain ⟨b,hb⟩ := hq.odd_of_ne_two hq2
        omega
      have hn6 : 0 < ((p-6:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < p-6)
      have hb6 := Cpos hn6
      have haux := grow_bound ht hb6.le (ih (p-6) (by omega) (by omega)) gap
      have hs2 : 1 < ((p-2:ℕ):ℝ) := by exact_mod_cast ht.one_lt
      have hb2 : 0 ≤ grow ((p-2:ℕ):ℝ) (C ((p-6:ℕ):ℝ)) := by
        have hpos := Cpos (show (0:ℝ) < ((p-2:ℕ):ℝ) by linarith)
        have hx : 0 < ((p-2:ℕ):ℝ) - 1 := by linarith
        unfold grow; positivity
      intro I e z he hf hz hs
      refine (grow_bound hpr hb2 haux gap' I e z he hf hz hs).trans ?_
      rw [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_sub (by omega : 6 ≤ p),
        Nat.cast_ofNat,Nat.cast_ofNat]
      exact grow_twin h11'
    · have h4 : 0 < ((p-4:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < p-4)
      intro I e z he hf hz hs
      refine (grow_bound hpr (Cpos h4).le (ih (p-4) (by omega) (by omega))
        (pgap hpr h11 ht) I e z he hf hz hs).trans ?_
      rw [Nat.cast_sub (by omega : 4 ≤ p), Nat.cast_ofNat]
      exact grow_four h11'

lemma comparison {p q k e : ℕ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    (hk : 3 ≤ k) (he : 0 < e) :
    (q:ℝ)^beta k / ((p:ℝ)*e) * (C p / wt k p) ≤ C q / e := by
  have hp0 : (0:ℝ) < p := by positivity
  have hq0 : (0:ℝ) < q := by positivity
  have hw : wt k p = (p:ℝ)^beta k / p := by
    rw [← Real.rpow_sub_one hp0.ne',beta,sub_right_comm,sub_self,zero_sub]; rfl
  have hh := Real.rpow_le_rpow_of_exponent_ge (div_pos hq0 hp0)
    ((div_le_one hp0).mpr (by exact_mod_cast hqp)) (beta_lb hk)
  rw [Real.div_rpow hq0.le hp0.le, Real.div_rpow hq0.le hp0.le] at hh
  rw [hw]; unfold C
  field_simp at hh ⊢
  exact hh

lemma terminal {S P : Finset ℕ} {n h : ℕ → ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hn : ∀ i ∈ S, 1 < n i) (hh : ∀ i ∈ S, 0 < h i ∧ h i ≤ k)
    (hsafe : ∀ i ∈ S, safe S n i (h i))
    (hno : ∀ i ∈ S, ∀ p, ¬Owner S n k i p)
    (hsupp : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ n i → p ∈ P)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ i ∈ S, wt (h i) (n i) ≤ ∑ p ∈ P, wt k p := by
  classical
  have hex := fun i (hi : i ∈ S) => lab_exists hn hi (hh i hi).1 (hh i hi).2 (hsafe i hi) (hno i hi)
  let d := fun i => if hi : i ∈ S then Classical.choose (hex i hi) else 0
  have hd : ∀ i ∈ S, Lab S n k (h i) i (d i) := by
    intro i hi; simpa [d,hi] using Classical.choose_spec (hex i hi)
  let f := fun i => (d i).maxPrimeFac
  have hm : ∀ i ∈ S, f i ∈ P := fun i hi =>
    hsupp i hi _ (Nat.prime_maxPrimeFac_of_one_lt (hd i hi).1)
      (Nat.maxPrimeFac_dvd.trans (hd i hi).2.1)
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro p hp
  let I := S.filter fun i => f i = p
  have hI : I ⊆ S := filter_subset _ _
  have hp' := hP p hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  let e := fun i => d i / p
  have hem : ∀ i ∈ I, p * e i = d i := by
    intro i hi
    apply Nat.mul_div_cancel'
    rw [← (mem_filter.mp hi).2]
    exact Nat.maxPrimeFac_dvd
  have he : ∀ i ∈ I, 1 < e i := by
    intro i hi
    have h1 := (hd i (hI hi)).1
    have hne : d i ≠ p := fun hx => (hd i (hI hi)).2.2.1 (hx.symm ▸ hp')
    have ht := hem i hi
    by_contra! hx
    rcases (show e i = 0 ∨ e i = 1 by omega) with h0 | h0
    · rw [h0,mul_zero] at ht; omega
    · rw [h0,mul_one] at ht; omega
  have hf : Fixed I e := by
    intro i hi j hj hij hu
    apply fixed_labels hn hd i (hI hi) j (hI hj)
    · rw [← hem i hi,← hem j hj]; exact mul_dvd_mul (dvd_refl _) hij
    intro q hq hqd
    rw [← hem j hj] at hqd
    rw [← hem i hi]
    exact hq.dvd_mul.mpr ((hq.dvd_mul.mp hqd).imp_right (hu _ hq))
  have hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ p := by
    intro i hi q hq hqd
    have ht := (hd i (hI hi)).1
    rw [← (mem_filter.mp hi).2]
    apply Nat.le_maxPrimeFac (by omega : d i ≠ 0) hq
    rw [← hem i hi]; exact dvd_mul_of_dvd_right hqd _
  have hcost : cost I e (fun i => wt (h i) (n i) * (C p / wt k p)) := by
    intro i hi q hq hqd
    have ht := (hd i (hI hi)).2.2.2.2 q hq.one_lt
      (by rw [← hem i hi]; exact dvd_mul_of_dvd_right hqd _)
    rw [← hem i hi,Nat.cast_mul] at ht
    have hpos : 0 ≤ C p / wt k p := by unfold C wt; positivity
    exact (mul_le_mul_of_nonneg_right ht hpos).trans
      (comparison hp'.one_lt hq.one_lt (hs i hi q hq hqd) hk (by have := he i hi; omega))
  have hu := all_bound p hp'.two_le I e _ he hf hcost hs
  rw [← sum_mul, ← mul_div_assoc] at hu
  have hc := Cpos hp0
  have hw : 0 < wt k p := by unfold wt; positivity
  rw [div_le_iff₀ hw,mul_comm (C p)] at hu
  exact le_of_mul_le_mul_right hu hc
