import KBasic
import KExp

/-! One-sided rounding bounds for the scalar evaluators. -/
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
open Real
namespace Whole.Grid.K
namespace CE

lemma scale_eq : (Fixed.S:ℝ) = (S:ℝ) := by
  change (↑((2:ℤ)^896):ℝ) = (↑((2:ℕ)^896):ℝ)
  rw [Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]

lemma scale_pow : (S:ℝ) = 2^896 := by
  change (↑((2:ℕ)^896):ℝ) = 2^896
  rw [Nat.cast_pow,Nat.cast_ofNat]

lemma rounded (a b : ℕ) (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b):ℝ)+1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb',div_le_iff₀ hb']
  have h : a < (a/b+1)*b := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ a hb
  exact ⟨flo a b,by exact_mod_cast h.le⟩

lemma ceil_div (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ up a b :=
  (div_le_iff₀ (by exact_mod_cast hb)).mpr (cei a b hb)

lemma clip_le {a b : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : (a:ℝ)-b ≤ z) :
    (↑(a-b):ℝ) ≤ z := by
  rcases le_total b a with hl|hl
  · rwa [Nat.cast_sub hl]
  rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero]
  exact hz

structure Under (p : ℕ) (x e : ℝ) : Prop where
  low : (p:ℝ) ≤ S*x
  high : (S:ℝ)*x ≤ p+e

variable {p q : ℕ} {x y e f : ℝ}

lemma Under.nn (hp : Under p x e) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hp.low) Spos

lemma Under.mul (hp : Under p x e) (hq : Under q y f) (hf : 0 ≤ f) :
    Under (p*q/S) (x*y) (1+e*y+f*x) := by
  obtain ⟨hl,hu⟩ := rounded (p*q) S S_pos
  rw [Nat.cast_mul] at hl hu
  have hx := hp.nn
  have hy := hq.nn
  refine ⟨hl.trans ((div_le_iff₀ Spos).mpr ?_),?_⟩
  · exact (mul_le_mul hp.low hq.low (by positivity) (mul_nonneg Spos.le hx)).trans_eq (by ring)
  have hm := (mul_le_mul_of_nonneg_right hp.high hy)
  have hn := (mul_le_mul_of_nonneg_left hq.high (Nat.cast_nonneg p))
  have he := mul_le_mul_of_nonneg_right hp.low hf
  apply le_of_mul_le_mul_right _ Spos
  have h₀ := (div_le_iff₀ Spos).mp hu
  linarith only [mul_le_mul_of_nonneg_right hm Spos.le,hn,he,h₀]

end CE
end Whole.Grid.K
