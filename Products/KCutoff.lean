module
public import Products.KFinal

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false


-- Multiply the endpoint weights by any nonnegative function which
-- decreases on passage from a prime to one of its multiples.
lemma transfer (k : ℕ) (hk : 2 ≤ k) (A : Finset ℕ)
    (ha : ∀ t ∈ A, 1 < t)
    (hs : ∀ t ∈ A, ∀ B ⊆ A.erase t, #B ≤ k → ¬ t ∣ ∏ b ∈ B, b)
    (g : ℕ → ℝ) (hg : ∀ n : ℕ, 0 ≤ g n)
    (hd : ∀ n ∈ A, ∀ p ∈ n.primeFactors, g n ≤ g p) :
    ∑ t ∈ A, wt k t * g t ≤ ∑ p ∈ A.biUnion Nat.primeFactors, wt k p * g p := by
  classical
  induction A using Finset.strongInductionOn generalizing g with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨a,haA,hmin⟩ := exists_min_image A g h
    let f := fun n => max 0 (g n - g a)
    have hf : ∀ n, 0 ≤ f n := fun _ => le_max_left _ _
    have hsub := erase_subset a A
    have hh := ih (A.erase a) (erase_ssubset haA) (fun t ht => ha t (hsub ht))
      (fun t ht B hb => hs t (hsub ht) B (fun b hbb =>
        mem_erase.mpr ⟨(mem_erase.mp (hb hbb)).1, hsub (mem_erase.mp (hb hbb)).2⟩))
      f hf (fun n hn p hp => max_le_max le_rfl (show g n - g a ≤ g p - g a by linarith [hd n (hsub hn) p hp]))
    let P := A.biUnion Nat.primeFactors
    have hPP : (A.erase a).biUnion Nat.primeFactors ⊆ P := by
      intro p hp
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨i,hsub hi,hp⟩
    have he : ∑ t ∈ A, wt k t * f t ≤ ∑ p ∈ P, wt k p * f p := by
      rw [← add_sum_erase A _ haA, show f a = 0 by simp [f],mul_zero,zero_add]
      refine hh.trans (sum_le_sum_of_subset_of_nonneg hPP ?_)
      intro p _ _
      exact mul_nonneg (by unfold wt; positivity) (hf p)
    have hmain : ∑ t ∈ A, wt k t ≤ ∑ p ∈ P, wt k p := k_primitive_endpoint k hk A ha hs
    have hadd := add_le_add (mul_le_mul_of_nonneg_right hmain (hg a)) he
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib] at hadd
    have heq : ∀ i, g a ≤ g i → wt k i * g a + wt k i * f i = wt k i * g i := by
      intro i hi
      unfold f
      rw [max_eq_right (sub_nonneg.mpr hi)]
      ring
    refine le_trans (le_of_eq (sum_congr rfl (fun i hi => (heq i (hmin i hi)).symm))) ?_
    refine hadd.trans (le_of_eq (sum_congr rfl ?_))
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact heq p ((hmin i hi).trans (hd i hi p hp))

theorem all_exponents (k : ℕ) (hk : 2 ≤ k) (A : Finset ℕ)
    (ha : ∀ t ∈ A, 1 < t)
    (hs : ∀ t ∈ A, ∀ B ⊆ A.erase t, #B ≤ k → ¬t ∣ ∏ b ∈ B, b)
    (r : ℝ) (hr : (k:ℝ)⁻¹ ≤ r) :
    (∑ t ∈ A, (t:ℝ) ^ (-r)) ≤ ∑ p ∈ A.biUnion Nat.primeFactors, (p:ℝ) ^ (-r) := by
  let g := fun i : ℕ => (i:ℝ) ^ ((k:ℝ)⁻¹ - r)
  have hg : ∀ i, 0 ≤ g i := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hd : ∀ n ∈ A, ∀ p ∈ n.primeFactors, g n ≤ g p := by
    intro n hn p hp
    obtain ⟨hpr,hpd,h0⟩ := Nat.mem_primeFactors.mp hp
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpr.pos)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpd) (by linarith)
  have hh := transfer k hk A ha hs g hg hd
  have heq : ∀ i : ℕ, 0 < i → wt k i * g i = (i:ℝ) ^ (-r) := by
    intro i hi
    unfold wt g
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  refine le_trans (le_of_eq (sum_congr rfl (fun i hi => (heq i (by have := ha i hi; omega)).symm))) ?_
  apply hh.trans
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,_,hp⟩ := mem_biUnion.mp hp
  exact heq p (Nat.mem_primeFactors.mp hp).1.pos

theorem cutoff (k : ℕ) (hk : 2 ≤ k) (A : Set ℕ)
    (ha : ∀ t ∈ A, 1 < t)
    (hs : ∀ t ∈ A, ∀ B : Finset ℕ, (∀ b ∈ B, b ∈ A ∧ b ≠ t) →
      B.card ≤ k → ¬t ∣ ∏ b ∈ B, b)
    (r : ℝ) (hr : (k:ℝ)⁻¹ ≤ r) (N : ℕ) [DecidablePred (· ∈ A)] :
    (∑ t ∈ range (N+1) with t ∈ A, (t:ℝ) ^ (-r)) ≤
     ∑ p ∈ range (N+1) with p.Prime, (p:ℝ) ^ (-r) := by
  let F := (range (N+1)).filter (· ∈ A)
  have hF : ∀ i ∈ F, i ∈ A := fun _ hi => (mem_filter.mp hi).2
  have hh := all_exponents k hk F (fun i hi => ha i (hF i hi))
    (fun t ht B hb => hs t (hF t ht) B (fun b hbb =>
      ⟨hF b (mem_erase.mp (hb hbb)).2,(mem_erase.mp (hb hbb)).1⟩)) r hr
  apply hh.trans
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
  obtain ⟨hpr,hpd,h0⟩ := Nat.mem_primeFactors.mp hpi
  exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpd).trans_lt
    (mem_range.mp (mem_filter.mp hi).1)),hpr⟩

end KPrim
end
