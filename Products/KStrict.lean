module
public import Products.KStatement

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim.Strict
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
lemma strict_budget {p k s : ℕ} (hp : 1 < p) (hk : 3 ≤ k) (hs : s < k) (hz : 0 < s) :
    wt k (p^(s+1)) + (s:ℝ) * (price p / k) < wt k p := by
  have hpp : 1 < (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hb := beta_lb hk
  have hb0 : 0 < beta k := by linarith
  have hm : 1 + mult p / 2 < (p:ℝ) ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hs' := Real.sq_sqrt hp0.le
    have hsn := Real.sqrt_nonneg (p:ℝ)
    unfold mult
    split
    · rename_i he
      have he' : (p:ℝ) = 2 := by exact_mod_cast he
      nlinarith
    · rename_i he
      have he' : 3 ≤ (p:ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      nlinarith
  have hm' : 1 + beta k * mult p < (p:ℝ) ^ beta k := by
    have hr : 1/(2*beta k) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have ha := mix (a:=beta k) (b:=0) hp0 (by positivity) hr
    rw [show 1/(2*beta k)*beta k+(1-1/(2*beta k))*0 = 1/2 by field_simp; ring,
      Real.rpow_zero] at ha
    have hh := hm.trans_le ha
    field_simp at hh
    linarith
  have htop : (p:ℝ)^(-1:ℝ) + ((k:ℝ)-1)*(price p/k) < wt k p := by
    rw [Real.rpow_neg hp0.le,Real.rpow_one]
    have eq : wt k p = (p:ℝ)^beta k / p := by
      rw [beta,Real.rpow_sub hp0,Real.rpow_one,wt,Real.rpow_neg hp0.le]
      field_simp
    rw [eq,price]
    unfold beta at hm' ⊢
    field_simp at hm' ⊢
    linarith
  let r : ℝ := (s:ℝ) / ((k:ℝ)-1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    have hsk : (s:ℝ)+1 ≤ k := by exact_mod_cast hs
    exact (div_le_iff₀ hk1).mpr (by linarith)
  have ha := mix (a:=-1) (b:=-(k:ℝ)⁻¹) hp0 hr hr'
  have eq : r * (-1) + (1-r) * (-(k:ℝ)⁻¹) = ((s:ℝ)+1) * (-(k:ℝ)⁻¹) := by
    unfold r; field_simp; ring
  have he : r * ((k:ℝ)-1) = s := div_mul_cancel₀ _ hk1.ne'
  rw [eq] at ha
  rw [wt, Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le, Nat.cast_add, Nat.cast_one]
  change _ ≤ r * (p:ℝ)^(-1:ℝ) + (1-r) * wt k p at ha
  linarith [mul_lt_mul_of_pos_left htop (show 0 < r by unfold r; positivity), congrArg (fun u : ℝ => u * (price p/k)) he]

lemma grow_four {p : ℝ} (hp : 11 ≤ p) : grow p (C (p-4)) < C p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hh : p/(p-1) * ((3*p-2*4)/(3*p)) + 1/p < 1 := by
    field_simp
    nlinarith
  unfold grow
  apply lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left
    (C_sub hp0 (show 0 ≤ p-4 by linarith)) (show 0 ≤ p/(p-1) by positivity)) _)
  convert mul_lt_mul_of_pos_right hh (Cpos hp0) using 1 <;> ring

lemma grow_twin {p : ℝ} (hp : 11 ≤ p) : grow p (grow (p-2) (C (p-6))) < C p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hp2 : 0 < p-2 := by linarith
  have hp3 : 0 < p-2-1 := by linarith
  have hcube : C (p-2)/(p-2) ≤ C p/(p-1) := by
    refine cube_rev (div_pos (Cpos hp2) hp2) (div_pos (Cpos hp0) hp1) ?_
    rw [div_pow,div_pow,Ccube hp2.le,Ccube hp0.le]
    field_simp
    nlinarith [sq_nonneg (p-3)]
  have hh : p/(p-1)*((p-2)/(p-2-1)*((3*p-2*6)/(3*p)) + 1/(p-1)) + 1/p < 1 := by
    field_simp
    nlinarith [sq_nonneg (p-4)]
  unfold grow
  calc
    _ ≤ p/(p-1)*((p-2)/(p-2-1)*(((3*p-2*6)/(3*p))*C p) + C p/(p-1)) + C p/p := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (C_sub hp0 (by linarith)) (by positivity)) hcube
    _ < _ := by
      convert mul_lt_mul_of_pos_right hh (Cpos hp0) using 1 <;> ring

lemma tiny2 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 2) :
    ∑ i ∈ I, z i < C 2 := by
  let R : Finset (Finset ℕ) := {{2}}
  have hm : ∀ i ∈ I, (e i).primeFactors ∈ R := by
    intro i hi
    have hs' : (e i).primeFactors ⊆ ({2} : Finset ℕ) := by
      intro q hq
      obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
      have hm := hs i hi q hq hdiv
      interval_cases q <;> revert hq <;> intro hp0 <;> first | decide | (exfalso; revert hp0; decide)
    have ha : (e i).primeFactors ≠ ∅ := by
      have h1 := he i hi
      exact Finset.ne_empty_iff_nonempty.mpr ⟨_, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime h1.ne', Nat.minFac_dvd _,by omega⟩⟩
    have ht : ∀ U ∈ ({2} : Finset ℕ).powerset, U ≠ ∅ → U ∈ R := by decide
    exact ht _ (mem_powerset.mpr hs') ha
  rw [← sum_fiberwise_of_maps_to (g := fun i => (e i).primeFactors) hm]
  unfold R

  rw [sum_singleton]
  have hx : (80000/100000 : ℝ) ≤ C 2 :=
    cube_rev (by norm_num) (Cpos (by norm_num)) (by rw [Ccube (by norm_num)]; norm_num)
  apply lt_of_lt_of_le _ hx
  have h := (part1 I e z he hf hz)
  exact h.trans_lt (by norm_num)

lemma tiny3 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 3) :
    ∑ i ∈ I, z i < C 3 := by
  let R : Finset (Finset ℕ) := {{2}, {3}, {2,3}}
  have hm : ∀ i ∈ I, (e i).primeFactors ∈ R := by
    intro i hi
    have hs' : (e i).primeFactors ⊆ ({2,3} : Finset ℕ) := by
      intro q hq
      obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
      have hm := hs i hi q hq hdiv
      interval_cases q <;> revert hq <;> intro hp0 <;> first | decide | (exfalso; revert hp0; decide)
    have ha : (e i).primeFactors ≠ ∅ := by
      have h1 := he i hi
      exact Finset.ne_empty_iff_nonempty.mpr ⟨_, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime h1.ne', Nat.minFac_dvd _,by omega⟩⟩
    have ht : ∀ U ∈ ({2,3} : Finset ℕ).powerset, U ≠ ∅ → U ∈ R := by decide
    exact ht _ (mem_powerset.mpr hs') ha
  rw [← sum_fiberwise_of_maps_to (g := fun i => (e i).primeFactors) hm]
  unfold R
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_singleton]
  have hx : (176000/100000 : ℝ) ≤ C 3 :=
    cube_rev (by norm_num) (Cpos (by norm_num)) (by rw [Ccube (by norm_num)]; norm_num)
  apply lt_of_lt_of_le _ hx
  have h := (add_le_add (part1 I e z he hf hz) (add_le_add (part2 I e z he hf hz) (part3 I e z he hf hz)))
  exact h.trans_lt (by norm_num)

lemma tiny5 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 5) :
    ∑ i ∈ I, z i < C 5 := by
  let R : Finset (Finset ℕ) := {{2}, {3}, {2,3}, {5}, {2,5}, {3,5}, {2,3,5}}
  have hm : ∀ i ∈ I, (e i).primeFactors ∈ R := by
    intro i hi
    have hs' : (e i).primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
      intro q hq
      obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
      have hm := hs i hi q hq hdiv
      interval_cases q <;> revert hq <;> intro hp0 <;> first | decide | (exfalso; revert hp0; decide)
    have ha : (e i).primeFactors ≠ ∅ := by
      have h1 := he i hi
      exact Finset.ne_empty_iff_nonempty.mpr ⟨_, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime h1.ne', Nat.minFac_dvd _,by omega⟩⟩
    have ht : ∀ U ∈ ({2,3,5} : Finset ℕ).powerset, U ≠ ∅ → U ∈ R := by decide
    exact ht _ (mem_powerset.mpr hs') ha
  rw [← sum_fiberwise_of_maps_to (g := fun i => (e i).primeFactors) hm]
  unfold R
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_singleton]
  have hx : (275000/100000 : ℝ) ≤ C 5 :=
    cube_rev (by norm_num) (Cpos (by norm_num)) (by rw [Ccube (by norm_num)]; norm_num)
  apply lt_of_lt_of_le _ hx
  have h := (add_le_add (part1 I e z he hf hz) (add_le_add (part2 I e z he hf hz) (add_le_add (part3 I e z he hf hz) (add_le_add (part4 I e z he hf hz) (add_le_add (part5 I e z he hf hz) (add_le_add (part6 I e z he hf hz) (part7 I e z he hf hz)))))))
  exact h.trans_lt (by norm_num)

lemma tiny7 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 7) :
    ∑ i ∈ I, z i < C 7 := by
  let R : Finset (Finset ℕ) := {{2}, {3}, {2,3}, {5}, {2,5}, {3,5}, {2,3,5}, {7}, {2,7}, {3,7}, {2,3,7}, {5,7}, {2,5,7}, {3,5,7}, {2,3,5,7}}
  have hm : ∀ i ∈ I, (e i).primeFactors ∈ R := by
    intro i hi
    have hs' : (e i).primeFactors ⊆ ({2,3,5,7} : Finset ℕ) := by
      intro q hq
      obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
      have hm := hs i hi q hq hdiv
      interval_cases q <;> revert hq <;> intro hp0 <;> first | decide | (exfalso; revert hp0; decide)
    have ha : (e i).primeFactors ≠ ∅ := by
      have h1 := he i hi
      exact Finset.ne_empty_iff_nonempty.mpr ⟨_, Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime h1.ne', Nat.minFac_dvd _,by omega⟩⟩
    have ht : ∀ U ∈ ({2,3,5,7} : Finset ℕ).powerset, U ≠ ∅ → U ∈ R := by decide
    exact ht _ (mem_powerset.mpr hs') ha
  rw [← sum_fiberwise_of_maps_to (g := fun i => (e i).primeFactors) hm]
  unfold R
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_insert (by decide)]
  rw [sum_singleton]
  have hx : (365500/100000 : ℝ) ≤ C 7 :=
    cube_rev (by norm_num) (Cpos (by norm_num)) (by rw [Ccube (by norm_num)]; norm_num)
  apply lt_of_lt_of_le _ hx
  have h := (add_le_add (part1 I e z he hf hz) (add_le_add (part2 I e z he hf hz) (add_le_add (part3 I e z he hf hz) (add_le_add (part4 I e z he hf hz) (add_le_add (part5 I e z he hf hz) (add_le_add (part6 I e z he hf hz) (add_le_add (part7 I e z he hf hz) (add_le_add (part8 I e z he hf hz) (add_le_add (part9 I e z he hf hz) (add_le_add (part10 I e z he hf hz) (add_le_add (part11 I e z he hf hz) (add_le_add (part12 I e z he hf hz) (add_le_add (part13 I e z he hf hz) (add_le_add (part14 I e z he hf hz) (part15 I e z he hf hz)))))))))))))))
  exact h.trans_lt (by norm_num)

lemma sharp_bound (p : ℕ) (hp : 2 ≤ p) : ∀ (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ), (∀ i ∈ I, 1 < e i) →
    Fixed I e → cost I e z →
    (∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ p) → ∑ i ∈ I, z i < C p := by
  have ih := fun j (_ : j < p) => all_bound j
  · by_cases hpr : p.Prime
    case neg =>
      have hp3 : 3 ≤ p := by
        by_contra! hx
        exact hpr (by rw [show p = 2 by omega]; decide)
      intro I e z he hf hz hs
      refine (ih (p-1) (by omega) (by omega) I e z he hf hz ?_).trans_lt ?_
      · intro i hi q hq hd
        have h := hs i hi q hq hd
        have hn : q ≠ p := fun heq => hpr (heq ▸ hq)
        omega
      · exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast (show p-1 < p by omega)) (by norm_num)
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
      refine (grow_bound hpr hb2 haux gap' I e z he hf hz hs).trans_lt ?_
      rw [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_sub (by omega : 6 ≤ p),
        Nat.cast_ofNat,Nat.cast_ofNat]
      exact grow_twin h11'
    · have h4 : 0 < ((p-4:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < p-4)
      intro I e z he hf hz hs
      refine (grow_bound hpr (Cpos h4).le (ih (p-4) (by omega) (by omega))
        (pgap hpr h11 ht) I e z he hf hz hs).trans_lt ?_
      rw [Nat.cast_sub (by omega : 4 ≤ p), Nat.cast_ofNat]
      exact grow_four h11'

lemma final_lt {S P : Finset ℕ} {n h : ℕ → ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hn : ∀ i ∈ S, 1 < n i) (hh : ∀ i ∈ S, 0 < h i ∧ h i ≤ k)
    (hsafe : ∀ i ∈ S, safe S n i (h i))
    (hno : ∀ i ∈ S, ∀ p, ¬Owner S n k i p)
    (hsupp : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ n i → p ∈ P)
    (hne : P.Nonempty) (hP : ∀ p ∈ P, p.Prime) :
    ∑ i ∈ S, wt (h i) (n i) < ∑ p ∈ P, wt k p := by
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
  apply sum_lt_sum_of_nonempty hne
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
  have hu := sharp_bound p hp'.two_le I e _ he hf hcost hs
  rw [← sum_mul, ← mul_div_assoc] at hu
  have hc := Cpos hp0
  have hw : 0 < wt k p := by unfold wt; positivity
  rw [div_lt_iff₀ hw,mul_comm (C p)] at hu
  exact lt_of_mul_lt_mul_right hu hc.le
