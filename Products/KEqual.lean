module
public import Products.KStrict

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 2000000
lemma composite_lt (k : ℕ) (hk : 3 ≤ k) (A P : Finset ℕ)
    (ha : ∀ t ∈ A, 1 < t)
    (hs : ∀ t ∈ A, ∀ B ⊆ A.erase t, #B ≤ k → ¬t ∣ ∏ b ∈ B, b)
    (hp : ∀ t ∈ A, ∀ p : ℕ, p.Prime → p ∣ t → p ∈ P)
    (hP : ∀ p ∈ P, p.Prime) (bad : ∃ a ∈ A, ¬a.Prime) :
    ∑ t ∈ A, wt k t < ∑ p ∈ P, wt k p := by
  induction A using Finset.strongInductionOn generalizing P with
  | _ A ih =>
    obtain ⟨a,haA,hna⟩ := bad
    by_cases hex : ∃ t ∈ A, ∃ p, Owner A id k t p
    case neg =>
      have h := ha a haA
      exact Strict.final_lt (h:=fun _ => k) (n:=id) hk ha (fun _ _ => ⟨by omega,le_rfl⟩)
        hs (fun i hi p ho => hex ⟨i,hi,p,ho⟩) hp
        ⟨a.minFac,hp a haA _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)⟩ hP
    obtain ⟨t,ht,p,ho⟩ := hex
    have hpp := hp t ht p ho.1 ho.2.1
    have hsub := erase_subset t A
    have hh : ∀ i ∈ A, 0 < k ∧ k ≤ k := fun _ _ => ⟨by omega,le_rfl⟩
    have hx : ∀ i ∈ A, FactorOK k k i 1 := by intro i hi; constructor <;> norm_num
    have hd : ∀ i, debt k k 1 i = wt k i := by
      intro i
      have hk0 : (0:ℝ) < k := by positivity
      rw [wt,debt,div_self hk0.ne',one_mul,one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
    rw [← add_sum_erase A _ ht, ← add_sum_erase P _ hpp]
    by_cases hz : (holders A id t p).Nonempty
    case neg =>
      have hfree : ∀ j ∈ A.erase t, ¬p ∣ j := fun j hj h => hz ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
      have hrest : (A.erase t).biUnion Nat.primeFactors ⊆ P.erase p := by
        intro q hq
        obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hq
        obtain ⟨hq',hdiv,_⟩ := Nat.mem_primeFactors.mp hi'
        exact mem_erase.mpr ⟨fun he => hfree i hi (he ▸ hdiv),hp i (hsub hi) q hq' hdiv⟩
      have ht1 := ha t ht
      have hle : p ≤ t := Nat.le_of_dvd (by omega) ho.2.1
      by_cases he : p = t
      · subst p
        exact add_lt_add_of_le_of_lt le_rfl (ih _ (erase_ssubset ht) _
          (fun i hi => ha i (hsub hi)) (fun i hi B hb => hs i (hsub hi) B (fun b hbb =>
            mem_erase.mpr ⟨(mem_erase.mp (hb hbb)).1,hsub (mem_erase.mp (hb hbb)).2⟩))
          (fun i hi q hq hd' => hrest (mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
            ⟨hq,hd',by have := ha i (hsub hi); omega⟩⟩)) (fun q hq => hP q (mem_erase.mp hq).2)
          ⟨a,mem_erase.mpr ⟨fun h => hna (h.symm ▸ ho.1),haA⟩,hna⟩)
      have hp0 := ho.1.pos
      refine add_lt_add_of_lt_of_le (Real.rpow_lt_rpow_of_neg (by positivity)
        (by exact_mod_cast (show p < t by omega)) (by exact neg_neg_of_pos (by positivity))) ?_
      exact (wide k hk _ (fun i hi => ha i (hsub hi)) (fun i hi B hb => hs i (hsub hi) B (fun b hbb =>
        mem_erase.mpr ⟨(mem_erase.mp (hb hbb)).1,hsub (mem_erase.mp (hb hbb)).2⟩))).trans
          (sum_le_sum_of_subset_of_nonneg hrest (fun _ _ _ => by unfold wt; positivity))
    let S := A
    let n : ℕ → ℕ := id
    let h : ℕ → ℕ := fun _ => k
    let x : ℕ → ℝ := fun _ => 1
    have hn : ∀ i ∈ S, 1 < n i := ha
    have hh2 : ∀ i ∈ S, h i ≤ k := fun _ _ => le_rfl
    have hsupp : ∀ i ∈ S, ∀ q : ℕ, q.Prime → q ∣ n i → q ∈ P := hp
    have hs' : ∀ i ∈ S, safe S n i (h i) := hs
    have hx' : ∀ i ∈ S, FactorOK k (h i) (n i) (x i) := hx
    have hr : (∑ j ∈ S.erase t, debt k (nextH n h p j) (nextX n x p j) (nextN n t p j)) ≤
        ∑ q ∈ P.erase p, wt k q := by
      refine aggregate (S.erase t) (P.erase p) (nextN n t p)
        (nextH n h p) (nextX n x p) k hk ?_ ?_ ?_ ?_ ?_ (fun q hq => hP q (mem_erase.mp hq).2)
      · exact fun j hj => next_large ht hj (hn j (hsub hj))
          (hs' j (hsub hj)) (hh j (hsub hj)).1 p
      · intro j hj; have := (hh2 j (hsub hj)); unfold nextH; split <;> omega
      · intro j hj
        by_cases hd : p ∣ n j
        · simp only [nextH,nextX,hd,ite_true]
          exact (hx' j (hsub hj)).next hk ((hh2 j (hsub hj))) hd (next_dvd n t p j)
            (next_clear ht hn ho hj)
        · simpa [nextN,nextH,nextX,hd] using hx' j (hsub hj)
      · exact fun j hj => next_safe ht hj (hs' j (hsub hj)) (hh j (hsub hj)).1 p
      · intro j hj q hq hqd
        exact mem_erase.mpr ⟨fun heq => next_clear ht hn ho hj (heq ▸ hqd),
          hsupp j (hsub hj) q hq (hqd.trans (next_dvd n t p j))⟩

    have h2 := others_cost (h:=h) (x:=x) hk ht hn hs' ho hh hx'
    have hnt := ha t ht
    have hle : p^(#(holders A id t p)+1) ≤ t := Nat.le_of_dvd (by omega)
      ((ho.1.pow_dvd_iff_le_factorization (by omega : t ≠ 0)).mpr (owner_val ha ho))
    have hp0 := ho.1.pos
    have h1 := Strict.strict_budget ho.1.one_lt hk ho.2.2.1 (card_pos.mpr hz)
    have hw : wt k t ≤ wt k (p^(#(holders A id t p)+1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hle) (by simp)
    change (∑ j ∈ A.erase t, debt k k 1 j) ≤ _ at h2
    simp only [hd] at h2
    exact (add_le_add hw h2).trans_lt (by rw [← add_assoc]; exact add_lt_add_of_lt_of_le h1 hr)

theorem endpoint_equality (k : ℕ) (hk : 2 ≤ k) (A : Finset ℕ)
    (ha : ∀ t ∈ A, 1 < t)
    (hs : ∀ t ∈ A, ∀ B ⊆ A.erase t, #B ≤ k → ¬t ∣ ∏ b ∈ B, b) :
    ((∑ t ∈ A, (t:ℝ) ^ (-(k:ℝ)⁻¹)) =
      ∑ p ∈ A.biUnion Nat.primeFactors, (p:ℝ) ^ (-(k:ℝ)⁻¹)) ↔ ∀ t ∈ A, t.Prime := by
  constructor
  · intro he
    by_cases hx : 3 ≤ k
    · by_contra! hb
      exact (composite_lt k hx A _ ha hs
        (fun i hi p hp hd => mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
          ⟨hp,hd,by have := ha i hi; omega⟩⟩)
        (by
          intro p hp
          obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
          exact (Nat.mem_primeFactors.mp h).1) hb).ne he
    have hk2 : k = 2 := by omega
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
    simp_rw [hw] at he
    exact h2.2.mp he

  · intro hp
    have hu : A.biUnion Nat.primeFactors = A := by
      ext p
      simp only [mem_biUnion]
      constructor
      · rintro ⟨t,ht,hp'⟩
        rw [(hp t ht).primeFactors,mem_singleton] at hp'
        exact hp'.symm ▸ ht
      · intro h
        exact ⟨p,h,by rw [(hp p h).primeFactors]; simp⟩
    rw [hu]

end KPrim
end
