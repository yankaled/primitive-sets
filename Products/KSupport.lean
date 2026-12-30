module
public import Products.KLabel

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false


def ac (S : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, e i ∣ e j → i = j

lemma reciprocal (P : Finset ℕ) (hp : ∀ p ∈ P, 1 < p)
    (hw : ∑ p ∈ P, 1/(p:ℝ) ≤ 1)
    (M : ℕ) (S : Finset ℕ) (e : ℕ → ℕ)
    (he : ∀ i ∈ S, 0 < e i ∧ e i ≤ M) (ha : ac S e)
    (hs : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ e i → p ∈ P) :
    ∑ i ∈ S, 1/(e i:ℝ) ≤ 1 := by
  classical
  induction M generalizing S e with
  | zero =>
    have hem : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by have := he i hi; omega
    simp [hem]
  | succ M ih =>
    by_cases h : ∃ i ∈ S, e i = 1
    · obtain ⟨i,hi,hei⟩ := h
      have heq : S = {i} := by
        ext j; simp only [mem_singleton]
        exact ⟨fun hj => (ha i hi j hj (by rw [hei]; simp)).symm,fun hj => hj.symm ▸ hi⟩
      simp [heq,hei]
    let f (i : ℕ) := (e i).minFac
    have hmap : ∀ i ∈ S, f i ∈ P := fun i hi =>
      hs i hi _ (Nat.minFac_prime (fun h1 => h ⟨i,hi,h1⟩)) (Nat.minFac_dvd _)
    rw [← sum_fiberwise_of_maps_to hmap]
    refine le_trans (sum_le_sum ?_) hw
    intro p hpp
    let K := S.filter fun i => f i = p
    have hK : K ⊆ S := filter_subset _ _
    let g := fun i => e i / p
    have hpm := hp p hpp
    have hpos : 0 < (p:ℝ) := by positivity
    have hd : ∀ i ∈ K, p ∣ e i := by
      intro i hi
      rw [← (mem_filter.mp hi).2]; exact Nat.minFac_dvd _
    have hmul : ∀ i ∈ K, p * g i = e i := fun i hi => Nat.mul_div_cancel' (hd i hi)
    have hu := ih K g (by
      intro i hi
      have ht := he i (hK hi)
      exact ⟨Nat.div_pos (Nat.le_of_dvd ht.1 (hd i hi)) (by omega),
        Nat.le_of_lt_succ ((Nat.div_lt_self ht.1 hpm).trans_le ht.2)⟩)
      (by
        intro i hi j hj hdiv
        apply ha i (hK hi) j (hK hj)
        rw [← hmul i hi, ← hmul j hj]
        exact mul_dvd_mul (dvd_refl _) hdiv)
      (fun i hi q hq hdq => hs i (hK hi) q hq (hdq.trans (Nat.div_dvd_of_dvd (hd i hi))))
    calc
      _ = (∑ i ∈ K, 1/(g i:ℝ)) / p := by
        rw [sum_div]; apply sum_congr rfl
        intro i hi; rw [← hmul i hi, Nat.cast_mul]; simp [div_eq_mul_inv,mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_right hu hpos.le

lemma reciprocal2 (M : ℕ) (S : Finset ℕ) (e : ℕ → ℕ)
    (he : ∀ i ∈ S, 0 < e i ∧ e i ≤ M) (ha : ac S e)
    (hs : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ e i → p ≤ 7) :
    ∑ i ∈ S, 1/(e i:ℝ) ≤ 2 := by
  classical
  induction M generalizing S e with
  | zero =>
    have hem : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by have := he i hi; omega
    simp [hem]
  | succ M ih =>
    let K := S.filter fun i => 2 ∣ e i
    let L := S.filter fun i => ¬2 ∣ e i
    have hK : K ⊆ S := filter_subset _ _
    have hL : L ⊆ S := filter_subset _ _
    let g := fun i => e i / 2
    have hd : ∀ i ∈ K, 2 ∣ e i := fun i hi => (mem_filter.mp hi).2
    have hmul : ∀ i ∈ K, 2 * g i = e i := fun i hi => Nat.mul_div_cancel' (hd i hi)
    have hu := ih K g (by
      intro i hi
      have ht := he i (hK hi)
      exact ⟨Nat.div_pos (Nat.le_of_dvd ht.1 (hd i hi)) (by omega),
        Nat.le_of_lt_succ ((Nat.div_lt_self ht.1 (by decide : 1 < 2)).trans_le ht.2)⟩)
      (by
        intro i hi j hj hdiv
        apply ha i (hK hi) j (hK hj)
        rw [← hmul i hi, ← hmul j hj]
        exact mul_dvd_mul (dvd_refl _) hdiv)
      (fun i hi q hq hdq => hs i (hK hi) q hq (hdq.trans (Nat.div_dvd_of_dvd (hd i hi))))
    have hev : (∑ i ∈ K, 1/(e i:ℝ)) = (∑ i ∈ K, 1/(g i:ℝ)) / 2 := by
      rw [sum_div]; apply sum_congr rfl
      intro i hi; rw [← hmul i hi, Nat.cast_mul, Nat.cast_ofNat]; simp [div_eq_mul_inv,mul_comm]
    have hod := reciprocal {3,5,7} (by simp) (by norm_num) (M+1) L e
      (fun i hi => he i (hL hi)) (fun i hi j hj => ha i (hL hi) j (hL hj)) (by
        intro i hi p hp hpd
        have h7 := hs i (hL hi) p hp hpd
        have h2 : p ≠ 2 := fun heq => (mem_filter.mp hi).2 (heq ▸ hpd)
        have := hp.two_le
        have := hp.odd_of_ne_two h2
        obtain ⟨a,ha⟩ := this
        simp; omega)
    rw [← sum_filter_add_sum_filter_not S (fun i => 2 ∣ e i)]
    change (∑ i ∈ K, 1/(e i:ℝ)) + (∑ i ∈ L, 1/(e i:ℝ)) ≤ 2
    linarith


def C (x : ℝ) := x ^ (2/3 : ℝ)
lemma Cpos {x : ℝ} (hx : 0 < x) : 0 < C x := by unfold C; positivity
lemma Ccube {x : ℝ} (hx : 0 ≤ x) : (C x)^3 = x^2 := by
  unfold C
  rw [← Real.rpow_mul_natCast hx, show (2/3:ℝ) * (↑(3:ℕ) : ℝ) = ↑(2:ℕ) by norm_num,
    Real.rpow_natCast]
lemma cube_rev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a^3 ≤ b^3) : a ≤ b := by
  by_contra! he
  exact h.not_gt (pow_lt_pow_left₀ he hb.le (by decide))

def cost (S : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) :=
  ∀ i ∈ S, ∀ q : ℕ, q.Prime → q ∣ e i → z i ≤ C q / e i

lemma on_support (P : Finset ℕ) (q : ℕ) (a b : ℝ)
    (hq : q ∈ P) (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 7) (ha : 0 < a) (hac : (q:ℝ)^2 ≤ a^3)
    (hb : (b = 1 ∧ (∑ p ∈ P, 1/(p:ℝ)) ≤ 1) ∨ b = 2)
    (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = P, z i ≤ a * b / ((∏ r ∈ P,r:ℕ):ℝ) := by
  let S := I.filter fun i => (e i).primeFactors = P
  let d : ℕ := ∏ r ∈ P,r
  let g := fun i => e i / d
  have hd : 0 < d := Finset.prod_pos (fun p h => by have := hp p h; omega)
  have hS : S ⊆ I := filter_subset _ _
  have hdv : ∀ i ∈ S, d ∣ e i := by
    intro i hi; unfold d; rw [← (mem_filter.mp hi).2]
    exact Nat.prod_primeFactors_dvd _
  have hh : ∀ i ∈ S, d * g i = e i := fun i hi => Nat.mul_div_cancel' (hdv i hi)
  have hg : ∀ i ∈ S, 0 < g i ∧ g i ≤ S.sup g := fun i hi =>
    ⟨Nat.div_pos (Nat.le_of_dvd (by have := he i (hS hi); omega) (hdv i hi)) hd,
     le_sup (f := g) hi⟩
  have hmem : ∀ i ∈ S, ∀ r : ℕ, r.Prime → r ∣ g i → r ∈ P := by
    intro i hi r hr hrp
    rw [← (mem_filter.mp hi).2]
    exact Nat.mem_primeFactors.mpr ⟨hr, hrp.trans (Nat.div_dvd_of_dvd (hdv i hi)),
      by have := he i (hS hi); omega⟩
  have hang : ac S g := by
    intro i hi j hj hdiv
    apply hf i (hS hi) j (hS hj)
    · rw [← hh i hi,← hh j hj]; exact mul_dvd_mul (dvd_refl _) hdiv
    intro r hr hrd
    have hrf := Nat.mem_primeFactors.mpr ⟨hr,hrd,by have := he j (hS hj); omega⟩
    rw [(mem_filter.mp hj).2, ← (mem_filter.mp hi).2] at hrf
    exact (Nat.mem_primeFactors.mp hrf).2.1
  have hu : (∑ i ∈ S, 1 / (g i:ℝ)) ≤ b := by
    rcases hb with ⟨rfl,hb⟩ | rfl
    · exact reciprocal P (fun p h => (hp p h).1) hb _ S g hg hang hmem
    · exact reciprocal2 _ S g hg hang (fun i hi r hr hrd => (hp r (hmem i hi r hr hrd)).2)
  have hq' : (0:ℝ) < q := by have := hp q hq; exact_mod_cast (by omega : 0 < q)
  have ha' : C q ≤ a := cube_rev (Cpos hq') ha (by rw [Ccube hq'.le]; exact hac)
  change (∑ i ∈ S, z i) ≤ a * b / (d:ℝ)
  calc
    _ ≤ ∑ i ∈ S, a / (d:ℝ) * (1 / (g i:ℝ)) := by
      apply sum_le_sum
      intro i hi
      have hqf : q ∈ (e i).primeFactors := by rw [(mem_filter.mp hi).2]; exact hq
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hqf
      refine (hz i (hS hi) q hpr hdiv).trans ?_
      rw [← hh i hi, Nat.cast_mul]
      refine (div_le_div_of_nonneg_right ha' (by positivity : 0 ≤ (d:ℝ)*g i)).trans ?_
      exact le_of_eq (by simp [div_eq_mul_inv,mul_assoc,mul_comm])
    _ = a / (d:ℝ) * (∑ i ∈ S, 1 / (g i:ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ a / (d:ℝ) * b := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring
