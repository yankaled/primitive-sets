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

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

lemma part1 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2}, z i ≤ (158741/100000:ℝ)*1/2 := by
  have h := on_support {2} 2 (158741/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part2 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {3}, z i ≤ (208009/100000:ℝ)*1/3 := by
  have h := on_support {3} 3 (208009/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part3 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2,3}, z i ≤ (158741/100000:ℝ)*1/6 := by
  have h := on_support {2,3} 2 (158741/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part4 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {5}, z i ≤ (292402/100000:ℝ)*1/5 := by
  have h := on_support {5} 5 (292402/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part5 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2,5}, z i ≤ (158741/100000:ℝ)*1/10 := by
  have h := on_support {2,5} 2 (158741/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part6 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {3,5}, z i ≤ (208009/100000:ℝ)*1/15 := by
  have h := on_support {3,5} 3 (208009/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part7 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2,3,5}, z i ≤ (158741/100000:ℝ)*2/30 := by
  have h := on_support {2,3,5} 2 (158741/100000) 2 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part8 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {7}, z i ≤ (365931/100000:ℝ)*1/7 := by
  have h := on_support {7} 7 (365931/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part9 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2,7}, z i ≤ (158741/100000:ℝ)*1/14 := by
  have h := on_support {2,7} 2 (158741/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part10 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {3,7}, z i ≤ (208009/100000:ℝ)*1/21 := by
  have h := on_support {3,7} 3 (208009/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part11 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2,3,7}, z i ≤ (158741/100000:ℝ)*1/42 := by
  have h := on_support {2,3,7} 2 (158741/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part12 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {5,7}, z i ≤ (292402/100000:ℝ)*1/35 := by
  have h := on_support {5,7} 5 (292402/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part13 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2,5,7}, z i ≤ (158741/100000:ℝ)*1/70 := by
  have h := on_support {2,5,7} 2 (158741/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part14 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {3,5,7}, z i ≤ (208009/100000:ℝ)*1/105 := by
  have h := on_support {3,5,7} 3 (208009/100000) 1 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma part15 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z) :
    ∑ i ∈ I with (e i).primeFactors = {2,3,5,7}, z i ≤ (158741/100000:ℝ)*2/210 := by
  have h := on_support {2,3,5,7} 2 (158741/100000) 2 (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) I e z he hf hz
  norm_num at h ⊢
  exact h

lemma tiny2 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 2) :
    ∑ i ∈ I, z i ≤ C 2 := by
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
  apply le_trans _ hx
  have h := (part1 I e z he hf hz)
  exact h.trans (by norm_num)

lemma tiny3 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 3) :
    ∑ i ∈ I, z i ≤ C 3 := by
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
  apply le_trans _ hx
  have h := (add_le_add (part1 I e z he hf hz) (add_le_add (part2 I e z he hf hz) (part3 I e z he hf hz)))
  exact h.trans (by norm_num)

lemma tiny5 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 5) :
    ∑ i ∈ I, z i ≤ C 5 := by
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
  apply le_trans _ hx
  have h := (add_le_add (part1 I e z he hf hz) (add_le_add (part2 I e z he hf hz) (add_le_add (part3 I e z he hf hz) (add_le_add (part4 I e z he hf hz) (add_le_add (part5 I e z he hf hz) (add_le_add (part6 I e z he hf hz) (part7 I e z he hf hz)))))))
  exact h.trans (by norm_num)

lemma tiny7 (I : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ) (he : ∀ i ∈ I, 1 < e i)
    (hf : Fixed I e) (hz : cost I e z)
    (hs : ∀ i ∈ I, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ 7) :
    ∑ i ∈ I, z i ≤ C 7 := by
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
  apply le_trans _ hx
  have h := (add_le_add (part1 I e z he hf hz) (add_le_add (part2 I e z he hf hz) (add_le_add (part3 I e z he hf hz) (add_le_add (part4 I e z he hf hz) (add_le_add (part5 I e z he hf hz) (add_le_add (part6 I e z he hf hz) (add_le_add (part7 I e z he hf hz) (add_le_add (part8 I e z he hf hz) (add_le_add (part9 I e z he hf hz) (add_le_add (part10 I e z he hf hz) (add_le_add (part11 I e z he hf hz) (add_le_add (part12 I e z he hf hz) (add_le_add (part13 I e z he hf hz) (add_le_add (part14 I e z he hf hz) (part15 I e z he hf hz)))))))))))))))
  exact h.trans (by norm_num)
