import Layers

/-! A flat ideal in the allowed prime semigroup has a single boundary rank.
The mask restricts the two optimality tests to the prescribed band. -/
open Set
namespace Whole.RangeOpt
open Last
variable {I : Set ℕ} {p r m d a N ℓ k j : ℕ} {s h : ℝ}

theorem projection_flat (hp : p.Prime) (hi : IdealOK I) (hb : Band I a N)
    (fl : Flat I r) (hrp : r < p) :
    ∃ j, a ≤ j ∧ j ≤ N ∧ ∀ n, n ≠ 0 → (∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) →
      (n ∈ boundary I ↔ rank n = j) := by
  obtain ⟨K,hK⟩ := profile_exists hp hrp fl hi ⟨N,hb.2⟩
  have he (x : ℕ) (hx : x ≠ 0) (hc : ∀ q : ℕ, q.Prime → q ∣ x → p ≤ q) :
      x ∈ I ↔ rank x < K 1 := by
    simpa only [one_mul] using hK 1 x (rank x) ⟨⟨hx,rfl⟩,hc⟩
  have hf (j : ℕ) : p^j ∈ I ↔ j < K 1 := by
    simpa only [one_mul] using hK 1 _ _ (rough_pow hp j)
  have ha : a ≤ K 1 := by
    by_contra! e
    exact lt_irrefl _ ((hf _).mp (hb.1 _ (pow_ne_zero _ hp.ne_zero) (by rw [rank_pow hp]; exact e)))
  have hN : K 1 ≤ N := by
    by_contra! e
    have h := hb.2 _ ((hf _).mpr e)
    rw [rank_pow hp] at h
    exact lt_irrefl _ h
  refine ⟨K 1,ha,hN,?_⟩
  intro x hx hc
  constructor
  · intro h
    have h1 : x ≠ 1 := by rintro rfl; exact h.2 hi.2.1
    obtain ⟨q,hq,d,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd := right_ne_zero_of_mul hx
    have hlo := (he d hd (fun l hl e => hc l hl (dvd_trans e (Nat.dvd_mul_left ..)))).mp
      (h.1.2 q d hq rfl)
    have hhi := mt (he _ hx hc).mpr h.2
    rw [rank_prime hq hd] at hhi ⊢
    omega
  intro hr
  refine ⟨⟨hx,?_⟩, fun h => (lt_irrefl _ (hr ▸ (he x hx hc).mp h))⟩
  intro q d hq e
  subst x
  have hd := right_ne_zero_of_mul hx
  rw [rank_prime hq hd] at hr
  exact (he d hd (fun l hl e => hc l hl (dvd_trans e (Nat.dvd_mul_left ..)))).mpr (by omega)

theorem rough_coeff (hd : d ≠ 0) (m j : ℕ) :
    mass (wt s h) ((fun x => d*x) '' rough m j) = (d : ℝ)^(-s) * U m j s (h+Real.log d) := by
  have inj : Function.Injective (fun x => d*x) := fun _ _ he => Nat.mul_left_cancel (Nat.pos_of_ne_zero hd) he
  rw [mass_image inj]
  unfold U mass
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases a : n ∈ rough m j
  · rw [indicator_of_mem a, indicator_of_mem a]
    have hn := a.1.1
    simp only [Function.comp_apply, wt, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg n),
      Real.log_mul (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hn), add_assoc, mul_div_assoc]
  · simp [a]
end Whole.RangeOpt
