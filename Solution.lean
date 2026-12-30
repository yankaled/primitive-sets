module
public import Products.KEqual
public import Products.ShiftedLower

/-!
# Critical exponents for k-primitive sets

Theorem 3.1 and Corollary 3.2 of Yan Kaled, *Extremal sums over primitive
and k-primitive sets*, together with the product case of Theorem 1.1 and
its obstruction for k = 1 below exponent one. The cutoff x is real.
-/

@[expose] public section
noncomputable section
open Finset
namespace PrimeComparison

/-- No member divides a product of at most k distinct other members. -/
def Primitive (k : ℕ) (A : Set ℕ) : Prop :=
  (∀ t ∈ A, 1 < t) ∧ ∀ t ∈ A, ∀ B : Finset ℕ, (∀ b ∈ B, b ∈ A ∧ b ≠ t) →
    B.card ≤ k → ¬ t ∣ ∏ b ∈ B, b

/-- Other members may occur repeatedly in the forbidden product. -/
def Strong (k : ℕ) (A : Set ℕ) : Prop :=
  (∀ t ∈ A, 1 < t) ∧ ∀ t ∈ A, ∀ B : Multiset ℕ, (∀ b ∈ B, b ∈ A ∧ b ≠ t) →
    B.card ≤ k → ¬ t ∣ B.prod

open Classical in
/-- Members of A at most x, for x nonnegative. -/
def through (A : Set ℕ) (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊ + 1)).filter (· ∈ A)

/-- The primes dominate the weight w at every real cutoff at least two. -/
def Dominates (w : ℕ → ℝ) (A : Set ℕ) : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    (∑ t ∈ through A x, w t) ≤ ∑ p ∈ through {p : ℕ | p.Prime} x, w p

/-- Pure power weight at exponent s. -/
def power (s : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-s)

/-- Power weight divided by the shifted natural logarithm. -/
def shifted (s h : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-s) / (Real.log n + h)

/-- The prime support pays for the full finite set at exponent 1/k.
Equality holds exactly when all members are prime. -/
theorem endpoint (k : ℕ) (hk : 2 ≤ k) (T : Finset ℕ)
    (ht : ∀ t ∈ T, 1 < t)
    (hs : ∀ t ∈ T, ∀ U ⊆ T.erase t, U.card ≤ k → ¬ t ∣ ∏ u ∈ U, u) :
    (∑ t ∈ T, (t : ℝ) ^ (-(k : ℝ)⁻¹)) ≤
      (∑ p ∈ T.biUnion Nat.primeFactors, (p : ℝ) ^ (-(k : ℝ)⁻¹)) ∧
    ((∑ t ∈ T, (t : ℝ) ^ (-(k : ℝ)⁻¹)) =
      (∑ p ∈ T.biUnion Nat.primeFactors, (p : ℝ) ^ (-(k : ℝ)⁻¹)) ↔
        ∀ t ∈ T, t.Prime) :=
  ⟨KPrim.k_primitive_endpoint k hk T ht hs, KPrim.endpoint_equality k hk T ht hs⟩

/-- Both sets of admissible exponents are closed rays with minimum 1/k. -/
theorem power_threshold (k : ℕ) (hk : 2 ≤ k) (s : ℝ) :
    ((∀ A, Primitive k A → Dominates (power s) A) ↔ (k : ℝ)⁻¹ ≤ s) ∧
    ((∀ A, Strong k A → Dominates (power s) A) ↔ (k : ℝ)⁻¹ ≤ s) :=
  ⟨KPrim.ordinary_iff hk s, KPrim.strong_iff hk s⟩

/-- The critical exponents for distinct and repeated factors coincide. -/
theorem infima (k : ℕ) (hk : 2 ≤ k) :
    sInf {s : ℝ | ∀ A, Primitive k A → Dominates (power s) A} = 1 / (k : ℝ) ∧
    sInf {s : ℝ | ∀ A, Strong k A → Dominates (power s) A} = 1 / (k : ℝ) :=
  KPrim.critical_exponents k hk

/-- For each fixed nonnegative shift the sharp threshold stays at 1/k. -/
theorem shifted_threshold (k : ℕ) (hk : 2 ≤ k) (s h : ℝ) (hh : 0 ≤ h) :
    ((∀ A, Primitive k A → Dominates (shifted s h) A) ↔ (k : ℝ)⁻¹ ≤ s) ∧
    ((∀ A, Strong k A → Dominates (shifted s h) A) ↔ (k : ℝ)⁻¹ ≤ s) :=
  ⟨KPrim.shifted_ordinary_iff hk s hh, KPrim.shifted_strong_iff hk s hh⟩

/-- At k = 1 every exponent below one fails, for every nonnegative shift. -/
theorem below_one (s h : ℝ) (hs : s < 1) (hh : 0 ≤ h) :
    ∃ A, Strong 1 A ∧ ¬Dominates (shifted s h) A :=
  KPrim.shifted_one_fails hs hh

end PrimeComparison
end
