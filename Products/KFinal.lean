module
public import Products.KRemove
public import Products.TwoPrimitive

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

lemma aggregate (S P : Finset ℕ) (n h : ℕ → ℕ) (x : ℕ → ℝ) (k : ℕ) (hk : 3 ≤ k)
    (hn : ∀ i ∈ S, 1 < n i) (hh : ∀ i ∈ S, h i ≤ k)
    (hx : ∀ i ∈ S, FactorOK k (h i) (n i) (x i))
    (hs : ∀ i ∈ S, safe S n i (h i))
    (hsupp : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ n i → p ∈ P)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ i ∈ S, debt k (h i) (x i) (n i) ≤ ∑ p ∈ P, wt k p := by
  classical
  induction S using Finset.strongInductionOn generalizing P n h x with
  | _ S ih =>
    by_cases hzero : ∃ t ∈ S, h t = 0
    · obtain ⟨t,ht,h0⟩ := hzero
      have hsub := erase_subset t S
      have hr := ih (S.erase t) (erase_ssubset ht) P n h x
        (fun i hi => hn i (hsub hi)) (fun i hi => hh i (hsub hi))
        (fun i hi => hx i (hsub hi)) (fun i hi U hu => hs i (hsub hi) U
          (fun j hj => mem_erase.mpr ⟨(mem_erase.mp (hu hj)).1,hsub (mem_erase.mp (hu hj)).2⟩))
        (fun i hi => hsupp i (hsub hi)) hP
      rw [← add_sum_erase S _ ht,h0, show debt k 0 (x t) (n t) = 0 by simp [debt],zero_add]
      exact hr
    have hh' : ∀ i ∈ S, 0 < h i ∧ h i ≤ k := fun i hi =>
      ⟨Nat.pos_of_ne_zero (fun he => hzero ⟨i,hi,he⟩), hh i hi⟩
    by_cases hex : ∃ t ∈ S, ∃ p : ℕ, Owner S n k t p
    case neg =>
      refine le_trans (sum_le_sum ?_) (terminal hk hn hh' hs
        (fun i hi p ho => hex ⟨i,hi,p,ho⟩) hsupp hP)
      intro i hi
      exact debt_le (hn i hi) (hh' i hi).1 (hh i hi) (hx i hi).pos (hx i hi).cap (hx i hi).initial
    obtain ⟨t,ht,p,ho⟩ := hex
    have hp := hsupp t ht p ho.1 ho.2.1
    have hsub := erase_subset t S
    have hr : (∑ j ∈ S.erase t, debt k (nextH n h p j) (nextX n x p j) (nextN n t p j)) ≤
        ∑ q ∈ P.erase p, wt k q := by
      refine ih (S.erase t) (erase_ssubset ht) (P.erase p) (nextN n t p)
        (nextH n h p) (nextX n x p) ?_ ?_ ?_ ?_ ?_ (fun q hq => hP q (mem_erase.mp hq).2)
      · exact fun j hj => next_large ht hj (hn j (hsub hj))
          (hs j (hsub hj)) (hh' j (hsub hj)).1 p
      · intro j hj; have := hh j (hsub hj); unfold nextH; split <;> omega
      · intro j hj
        by_cases hd : p ∣ n j
        · simp only [nextH,nextX,hd,ite_true]
          exact (hx j (hsub hj)).next hk (hh j (hsub hj)) hd (next_dvd n t p j)
            (next_clear ht hn ho hj)
        · simpa [nextN,nextH,nextX,hd] using hx j (hsub hj)
      · exact fun j hj => next_safe ht hj (hs j (hsub hj)) (hh' j (hsub hj)).1 p
      · intro j hj q hq hqd
        exact mem_erase.mpr ⟨fun heq => next_clear ht hn ho hj (heq ▸ hqd),
          hsupp j (hsub hj) q hq (hqd.trans (next_dvd n t p j))⟩
    have h1 := owner_cost hk ht hn ho (hh' t ht) (hx t ht)
    have h2 := others_cost hk ht hn hs ho hh' hx
    rw [← add_sum_erase S _ ht, ← add_sum_erase P _ hp]
    exact (add_le_add_right h2 _).trans (by rw [← add_assoc]; exact add_le_add h1 hr)

lemma wide (k : ℕ) (hk : 3 ≤ k) (A : Finset ℕ)
    (ha : ∀ t ∈ A, 1 < t)
    (hs : ∀ t ∈ A, ∀ B ⊆ A.erase t, #B ≤ k → ¬t ∣ ∏ b ∈ B, b) :
    (∑ t ∈ A, wt k t) ≤ ∑ p ∈ A.biUnion Nat.primeFactors, wt k p := by
  have hh := aggregate A (A.biUnion Nat.primeFactors) (fun i => i) (fun _ => k)
    (fun _ => 1) k hk ha (fun _ _ => le_rfl)
    (by intro i hi; constructor <;> norm_num)
    hs
    (fun i hi p hp hd => mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨hp,hd,by have := ha i hi; omega⟩⟩)
    (by
      intro p hp
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
      exact (Nat.mem_primeFactors.mp h).1)
  apply le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro i hi
  have hk0 : (0:ℝ) < k := by positivity
  rw [wt,debt,div_self hk0.ne',one_mul,one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]

/-- The unrestricted endpoint. The empty product cannot be a witness since t > 1. -/
theorem k_primitive_endpoint (k : ℕ) (hk : 2 ≤ k) (A : Finset ℕ)
    (ha : ∀ t ∈ A, 1 < t)
    (hs : ∀ t ∈ A, ∀ B ⊆ A.erase t, B.card ≤ k → ¬t ∣ ∏ b ∈ B, b) :
    (∑ t ∈ A, (t:ℝ) ^ (-(k:ℝ)⁻¹)) ≤
     ∑ p ∈ A.biUnion Nat.primeFactors, (p:ℝ) ^ (-(k:ℝ)⁻¹) := by
  by_cases hx : 3 ≤ k
  · exact wide k hx A ha hs
  have he : k = 2 := by omega
  subst k
  have h1 : ∀ t ∈ A, ∀ u ∈ A, t ∣ u → t = u := by
    intro t ht u hu hd
    by_contra hne
    exact hs t ht {u} (singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm hne,hu⟩))
      (by simp) (by rw [prod_singleton]; exact hd)
  have h2 := TwoPrimitive.two_primitive_inverse_sqrt A ha h1 (by
    intro t ht u hu v hv htu htv huv hd
    exact hs t ht {u,v} (insert_subset (mem_erase.mpr ⟨htu.symm,hu⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨htv.symm,hv⟩))) (by simp [huv])
      (by rw [prod_insert (by simp [huv]),prod_singleton]; exact hd))
  have hw : ∀ n : ℕ, (n:ℝ)^(-((2:ℕ):ℝ)⁻¹) = 1 / √(n:ℝ) := by
    intro n; rw [Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]; norm_num [one_div]
  simp_rw [hw]
  exact h2.1

end KPrim
end
