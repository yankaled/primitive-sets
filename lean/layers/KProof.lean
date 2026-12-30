import KDefs
import FixedProof

namespace Whole.Grid.K
def I.Ok (a : I) (x : ℝ) : Prop := (a.lo:ℝ) ≤ (S:ℝ)*x ∧ (S:ℝ)*x ≤ (a.hi:ℝ)
def I.LogOK (a : I) (x : ℝ) : Prop := a.Ok (x+1)
end Whole.Grid.K
