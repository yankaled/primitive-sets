import Layers
open Set
noncomputable section
namespace Whole.RangeOpt
def allowed (p a N : ℕ) : Set ℕ := {n | n ≠ 0 ∧ a ≤ rank n ∧ rank n ≤ N ∧ ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q}
def WinsOn (p a N : ℕ) (w : ℕ → ℝ) (A : Set ℕ) := Primitive A ∧ A ⊆ allowed p a N ∧ ∀ B, Primitive B → B ⊆ allowed p a N → mass w B ≤ mass w A
def masked (p a N : ℕ) (s h : ℝ) := (allowed p a N).indicator (wt s h)
def Clean (p a : ℕ) (I : Set ℕ) := ∀ n ∈ I, a ≤ rank n → ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q
end Whole.RangeOpt

