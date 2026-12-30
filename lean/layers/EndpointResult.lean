import Endpoint

/-! Unconditional form with the root, threshold, constants, and minimization
specified in the conclusion. -/
noncomputable section
open Real Filter Set Topology
namespace Whole.Checked
open Eight

theorem theorem_eight :
    ∃ y : ℝ, Root y ∧ (∀ u, Root u → u = y) ∧
    U 2 1 1 hStar = 1 ∧ (∀ h : ℝ, 0 ≤ h → (U 2 1 1 h = 1 ↔ h = hStar)) ∧
    0 < dStar hStar ∧
    HasSum (fun p : {n : ℕ | n.Prime} =>
      1/((p.val:ℝ) * (log p.val + hStar)^2)) (dStar hStar) ∧
    HasProd (dFactor (z y)) (D (z y)) ∧
    (∀ h : ℝ, Small.Six.G 3 h 2 0 = (Po:ℂ)) ∧
    (∀ v : ℝ, IsLeast (Set.range (fun k : ℤ =>
      A Po y * (2:ℝ)^(v-k) + C y * y^((k:ℝ)-v))) (oscillation y v)) ∧
    (∀ᶠ u in 𝓝[>] (0:ℝ), IsLeast (crossings (1+u)) (threshold (1+u))) ∧
    (∃ M : ℝ, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ j : ℕ, 2 ≤ j →
      U 2 j (1+u) (threshold (1+u)) = U 2 1 (1+u) (threshold (1+u)) →
      |(j:ℝ) - R y (time u)| ≤ M) ∧
    (∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 0) ∧ ∀ u : ℝ,
      threshold (1+u) - hStar = B y (time u) / dStar hStar *
        (oscillation y (R y (time u)) + r u)) ∧
    (∀ v, 0 < oscillation y v) ∧ Continuous (oscillation y) ∧
    Function.Periodic (oscillation y) 1 ∧ (∃ v w, oscillation y v < oscillation y w) := by
  obtain ⟨y,hy,hu⟩ := unique_root
  exact ⟨y,hy,hu,hStar_spec,fun _ hh => hStar_unique hh,dStar_pos farhi_anchor.pos,
    dStar_sum,D_product ⟨hy.zpos.le,hy.zlt.le⟩,Po_eq,oscillation_min hy,
    Eight.theorem_eight hy⟩

end Whole.Checked
