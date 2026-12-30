import LogZeta

/-! Euler's transformation of the alternating zeta series. Complete
monotonicity follows by differentiating each finite difference. Pairing
consecutive terms gives the exact finite expansion with a positive tail. -/
noncomputable section
open Real Set
namespace Whole.Grid
variable {s x : ℝ}

/-- Forward differences with the convention Δf(x) = f(x) - f(x+1). -/
def etaDiff (s : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x^(-s)
  | k+1, x => etaDiff s k x - etaDiff s k (x+1)

def etaSum (s : ℝ) (N : ℕ) :=
  ∑ k ∈ Finset.range N, etaDiff s k 1 / (2:ℝ)^(k+1)

end Whole.Grid
