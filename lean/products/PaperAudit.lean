import KEqual
import KLower

/-! Statements in manuscript order. The proofs import the released development. -/
open Finset Real
namespace KPrim.Paper

/-- Theorem 1. The endpoint estimate and its exact equality case. -/
theorem theorem1 (k : ℕ) (hk : 2 ≤ k) (T : Finset ℕ)
    (ht : ∀ t ∈ T, 1 < t)
    (hs : ∀ t ∈ T, ∀ U ⊆ T.erase t, #U ≤ k → ¬ t ∣ ∏ u ∈ U, u) :
    (∑ t ∈ T, (t : ℝ) ^ (-(k : ℝ)⁻¹)) ≤
      (∑ p ∈ T.biUnion Nat.primeFactors, (p : ℝ) ^ (-(k : ℝ)⁻¹)) ∧
    ((∑ t ∈ T, (t : ℝ) ^ (-(k : ℝ)⁻¹)) =
      (∑ p ∈ T.biUnion Nat.primeFactors, (p : ℝ) ^ (-(k : ℝ)⁻¹)) ↔
        ∀ t ∈ T, t.Prime) :=
  ⟨k_primitive_endpoint k hk T ht hs, endpoint_equality k hk T ht hs⟩

/-- Corollary 2. Both closed rays and both infima. -/
theorem corollary2 (k : ℕ) (hk : 2 ≤ k) :
    (∀ r : ℝ, (∀ T, Primitive k T → Dominates T r) ↔ 1 / (k : ℝ) ≤ r) ∧
    (∀ r : ℝ, (∀ T, Strong k T → Dominates T r) ↔ 1 / (k : ℝ) ≤ r) ∧
    tau k = 1 / (k : ℝ) ∧ tauStrong k = 1 / (k : ℝ) := by
  refine ⟨fun r => ?_, fun r => ?_, critical_exponents k hk⟩
  · simpa only [one_div] using ordinary_iff hk r
  · simpa only [one_div] using strong_iff hk r

/-- Lemma 3. At a surviving index t, h is its remaining witness count. -/
theorem lemma3 (I : Finset ℕ) (n : ℕ → ℕ) (k t h : ℕ)
    (hn : ∀ j ∈ I, 1 < n j) (ht : t ∈ I) (hh : 0 < h) (hk : h ≤ k)
    (hs : safe I n t h) (hno : ∀ p, ¬ Owner I n k t p) :
    ∃ d : ℕ, 1 < d ∧ d ∣ n t ∧ ¬ d.Prime ∧
      (n t : ℝ) ^ (-(h : ℝ)⁻¹) ≤ (d.minFac : ℝ) ^ (1 - (k : ℝ)⁻¹) / d ∧
      ∀ u ∈ I, u ≠ t → d ∣ n u → ∀ p : ℕ, p.Prime → p ∣ d →
        (n u).factorization p < (n t).factorization p := by
  obtain ⟨d, hd, hdv, hcomp, hdom, hw⟩ := lab_exists hn ht hh hk hs hno
  exact ⟨d, hd, hdv, hcomp, hw _ (Nat.minFac_prime hd.ne').one_lt
    (Nat.minFac_dvd d), hdom⟩

/-- Lemma 4. A separate divisibility antichain on each prime support.
The exponent b is any real number at least 2/3. -/
theorem lemma4 (p : ℕ) (hp : p.Prime) (b : ℝ) (hb : 2/3 ≤ b)
    (E : Finset ℕ) (he : ∀ e ∈ E, 1 < e)
    (hs : ∀ e ∈ E, ∀ q : ℕ, q.Prime → q ∣ e → q ≤ p)
    (ha : ∀ e ∈ E, ∀ f ∈ E, e.primeFactors = f.primeFactors → e ∣ f → e = f) :
    (∑ e ∈ E, (e.minFac : ℝ) ^ b / e) < (p : ℝ) ^ b := by
  have hf : Fixed E id := by
    intro i hi j hj hij hrev
    change i ∣ j at hij
    refine ha i hi j hj ?_ hij
    ext q
    have hi0 := he i hi
    have hj0 := he j hj
    simp only [Nat.mem_primeFactors]
    exact ⟨fun ⟨hq, hd, _⟩ => ⟨hq, hd.trans hij, by omega⟩,
      fun ⟨hq, hd, _⟩ => ⟨hq, hrev q hq hd, by omega⟩⟩
  have hz : cost E id (fun e => C e.minFac / e) := by
    intro e _ q hq hd
    have hle : e.minFac ≤ q := Nat.minFac_le_of_dvd hq.one_lt hd
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hle) (by norm_num : (0 : ℝ) ≤ 2/3)) (by positivity)
  have hbase := Strict.sharp_bound p hp.two_le E id _ he hf hz hs
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpb := Real.rpow_pos_of_pos hp0 b
  apply (div_lt_one hpb).mp
  refine lt_of_le_of_lt ?_ ((div_lt_one (Cpos hp0)).mpr hbase)
  rw [Finset.sum_div, Finset.sum_div]
  apply sum_le_sum
  intro e hem
  have hq := Nat.minFac_prime (he e hem).ne'
  have hq0 : 0 < (e.minFac : ℝ) := by exact_mod_cast hq.pos
  have hle := hs e hem _ hq (Nat.minFac_dvd e)
  have h := Real.rpow_le_rpow_of_exponent_ge (div_pos hq0 hp0)
    ((div_le_one hp0).mpr (by exact_mod_cast hle)) hb
  rw [Real.div_rpow hq0.le hp0.le, Real.div_rpow hq0.le hp0.le] at h
  rw [div_right_comm, div_right_comm (C _)]
  exact div_le_div_of_nonneg_right h (by positivity)

#print Primitive
#print Strong
#print through
#check mem_through
#print Dominates
#print tau
#print tauStrong
#print safe
#print holders
#print Owner

#check theorem1
#print axioms theorem1
#check corollary2
#print axioms corollary2
#check lemma3
#print axioms lemma3
#check lemma4
#print axioms lemma4
end KPrim.Paper

