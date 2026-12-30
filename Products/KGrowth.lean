module
public import Products.KSupport

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

def grow (p B : ℝ) := p/(p-1)*B + C p / p

lemma C_sub {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ p-r) :
    C (p-r) ≤ ((3*p-2*r)/(3*p))*C p := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3)
    (div_nonneg hr hp.le) (show (0:ℝ) ≤ 1 by norm_num) (by norm_num)
  rw [Real.div_rpow hr hp.le,Real.one_rpow,mul_one,mul_one] at h
  change C (p-r)/C p ≤ _ at h
  rw [div_le_iff₀ (Cpos hp)] at h
  convert h using 2
  field_simp
  ring

lemma grow_four {p : ℝ} (hp : 11 ≤ p) : grow p (C (p-4)) ≤ C p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hh : p/(p-1) * ((3*p-2*4)/(3*p)) + 1/p ≤ 1 := by
    field_simp
    nlinarith
  unfold grow
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (C_sub hp0 (show 0 ≤ p-4 by linarith)) (show 0 ≤ p/(p-1) by positivity)) _)
  convert mul_le_mul_of_nonneg_right hh (Cpos hp0).le using 1 <;> ring

lemma grow_twin {p : ℝ} (hp : 11 ≤ p) : grow p (grow (p-2) (C (p-6))) ≤ C p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hp2 : 0 < p-2 := by linarith
  have hp3 : 0 < p-2-1 := by linarith
  have hcube : C (p-2)/(p-2) ≤ C p/(p-1) := by
    refine cube_rev (div_pos (Cpos hp2) hp2) (div_pos (Cpos hp0) hp1) ?_
    rw [div_pow,div_pow,Ccube hp2.le,Ccube hp0.le]
    field_simp
    nlinarith [sq_nonneg (p-3)]
  have hh : p/(p-1)*((p-2)/(p-2-1)*((3*p-2*6)/(3*p)) + 1/(p-1)) + 1/p ≤ 1 := by
    field_simp
    nlinarith [sq_nonneg (p-4)]
  unfold grow
  calc
    _ ≤ p/(p-1)*((p-2)/(p-2-1)*(((3*p-2*6)/(3*p))*C p) + C p/(p-1)) + C p/p := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (C_sub hp0 (by linarith)) (by positivity)) hcube
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hh (Cpos hp0).le using 1 <;> ring

def Bound (p : ℕ) (B : ℝ) :=
  ∀ (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ), (∀ i ∈ I, 1 < e i) →
    Fixed I e → cost I e z →
    (∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ p) → ∑ i ∈ I, z i ≤ B

lemma fixed_sub {I J : Finset ℕ} {e : ℕ → ℕ} (h : Fixed I e) (hs : J ⊆ I) :
    Fixed J e := fun i hi j hj => h i (hs hi) j (hs hj)

lemma mixed {p v : ℕ} {B : ℝ} (hp : p.Prime) (hb : 0 ≤ B) (hprev : Bound v B)
    (hgap : ∀ q : ℕ, q.Prime → q < p → q ≤ v)
    (M : ℕ) (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ)
    (he : ∀ i ∈ I, 1 < e i ∧ e i ≤ M) (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ p)
    (hm : ∀ i ∈ I, ∃ q : ℕ, q.Prime ∧ q ∣ e i ∧ q ≠ p) :
    ∑ i ∈ I, z i ≤ (p:ℝ)/(p-1)*B := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < p-1 := by linarith
  induction M generalizing I e z with
  | zero =>
    have hem : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by have := he i hi; omega
    rw [hem,sum_empty]; positivity
  | succ M ih =>
    let K := I.filter fun i => p ∣ e i
    let J := I.filter fun i => ¬p ∣ e i
    have hK : K ⊆ I := filter_subset _ _
    have hJ : J ⊆ I := filter_subset _ _
    have hu := hprev J e z (fun i hi => (he i (hJ hi)).1) (fixed_sub hf hJ)
      (fun i hi => hz i (hJ hi)) (by
        intro i hi q hq hdiv
        apply hgap q hq
        exact lt_of_le_of_ne (hs i (hJ hi) q hq hdiv) (fun heq => (mem_filter.mp hi).2 (heq ▸ hdiv)))
    let g := fun i => e i / p
    have hd : ∀ i ∈ K, p ∣ e i := fun i hi => (mem_filter.mp hi).2
    have heq : ∀ i ∈ K, p * g i = e i := fun i hi => Nat.mul_div_cancel' (hd i hi)
    have hm' : ∀ i ∈ K, ∃ q : ℕ, q.Prime ∧ q ∣ g i ∧ q ≠ p := by
      intro i hi
      obtain ⟨q,hq,hqd,hne⟩ := hm i (hK hi)
      rw [← heq i hi] at hqd
      exact ⟨q,hq,(hq.dvd_mul.mp hqd).resolve_left
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)),hne⟩
    have heg : ∀ i ∈ K, 1 < g i ∧ g i ≤ M := by
      intro i hi
      obtain ⟨q,hq,hqd,_⟩ := hm' i hi
      have h := he i (hK hi)
      have hg : 0 < g i := Nat.div_pos (Nat.le_of_dvd (by omega) (hd i hi)) hp.pos
      exact ⟨hq.one_lt.trans_le (Nat.le_of_dvd hg hqd),
        Nat.le_of_lt_succ ((Nat.div_lt_self (by omega) hp.one_lt).trans_le h.2)⟩
    have hg : Fixed K g := by
      intro i hi j hj hdiv hs'
      apply hf i (hK hi) j (hK hj)
      · rw [← heq i hi,← heq j hj]; exact mul_dvd_mul (dvd_refl _) hdiv
      intro q hq hqd
      rw [← heq j hj] at hqd
      rw [← heq i hi]
      exact hq.dvd_mul.mpr ((hq.dvd_mul.mp hqd).imp_right (hs' _ hq))
    have hdg : ∀ i ∈ K, g i ∣ e i := fun i hi => Nat.div_dvd_of_dvd (hd i hi)
    have hzg : cost K g (fun i => (p:ℝ)*z i) := by
      intro i hi q hq hqd
      have hut := hz i (hK hi) q hq (hqd.trans (hdg i hi))
      have hgp : (0:ℝ) < g i := by exact_mod_cast (show 0 < g i by have := heg i hi; omega)
      rw [← heq i hi,Nat.cast_mul,le_div_iff₀ (by positivity)] at hut
      change (p:ℝ) * z i ≤ _
      rw [le_div_iff₀ hgp,mul_comm (p:ℝ),mul_assoc]
      exact hut
    have ht := ih K g _ heg hg hzg (fun i hi q hq hqd =>
      hs i (hK hi) q hq (hqd.trans (hdg i hi))) hm'
    rw [← mul_sum] at ht
    rw [← sum_filter_add_sum_filter_not I (fun i => p ∣ e i)]
    change (∑ i ∈ K, z i) + ∑ i ∈ J, z i ≤ _
    refine (add_le_add ((le_div_iff₀ hp0).mpr (by rwa [mul_comm] : (∑ i ∈ K, z i) * p ≤
      (p:ℝ)/(p-1)*B)) hu).trans ?_
    exact le_of_eq (by field_simp; ring)


lemma grow_bound {p v : ℕ} {B : ℝ} (hp : p.Prime) (hb : 0 ≤ B) (hprev : Bound v B)
    (hgap : ∀ q : ℕ, q.Prime → q < p → q ≤ v) :
    Bound p (grow p B) := by
  classical
  intro I e z he hf hz hs
  let f (i : ℕ) := ∃ q : ℕ, q.Prime ∧ q ∣ e i ∧ q ≠ p
  let A := I.filter f
  let J := I.filter fun i => ¬f i
  have hA : A ⊆ I := filter_subset _ _
  have hJ : J ⊆ I := filter_subset _ _
  have ha := mixed hp hb hprev hgap (I.sup e) A e z
    (fun i hi => ⟨he i (hA hi),le_sup (f:=e) (hA hi)⟩) (fixed_sub hf hA)
    (fun i hi => hz i (hA hi)) (fun i hi => hs i (hA hi)) (fun i hi => (mem_filter.mp hi).2)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [← sum_filter_add_sum_filter_not I f]
  apply add_le_add ha
  change (∑ i ∈ J, z i) ≤ C p / p
  rcases J.eq_empty_or_nonempty with hem | ⟨i,hi⟩
  · rw [hem,sum_empty]; exact div_nonneg (Cpos hp0).le hp0.le
  have hon : ∀ j ∈ J, ∀ q : ℕ, q.Prime → q ∣ e j → q = p := by
    intro j hj q hq hqd
    by_contra h
    exact (mem_filter.mp hj).2 ⟨q,hq,hqd,h⟩
  have hd : ∀ j ∈ J, p ∣ e j := by
    intro j hj
    have hq := hon j hj _ (Nat.minFac_prime (he j (hJ hj)).ne') (Nat.minFac_dvd _)
    exact hq ▸ Nat.minFac_dvd (e j)
  have huniq : ∀ a ∈ J, ∀ b ∈ J, (e a).factorization p ≤ (e b).factorization p → a = b := by
    intro a h1 b h2 hv
    apply hf a (hJ h1) b (hJ h2)
    · have hh1 := he a (hJ h1)
      have hh2 := he b (hJ h2)
      apply (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp
      intro q
      by_cases hq : q.Prime
      · by_cases hqa : q ∣ e a
        · rw [hon a h1 q hq hqa]; exact hv
        · rw [Nat.factorization_eq_zero_of_not_dvd hqa]; omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; omega
    intro q hq hqd
    rw [hon b h2 q hq hqd]; exact hd a h1
  have hji : J = {i} := by
    ext j; simp only [mem_singleton]
    refine ⟨fun hj => ?_,fun h => h.symm ▸ hi⟩
    rcases le_total ((e j).factorization p) ((e i).factorization p) with h | h
    · exact huniq j hj i hi h
    · exact (huniq i hi j hj h).symm
  rw [hji,sum_singleton]
  refine (hz i (hJ hi) p hp (hd i hi)).trans ?_
  exact div_le_div₀ (Cpos hp0).le le_rfl hp0 (by
    exact_mod_cast Nat.le_of_dvd (by have := he i (hJ hi); omega) (hd i hi))
