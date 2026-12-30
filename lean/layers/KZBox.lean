import KBasic
import KZeta

noncomputable section
namespace Whole.Grid.K.Z

variable {x y : ℝ} {a b : I}

lemma gap_ok (ha : a.Ok x) (hb : b.Ok y) (h : y ≤ x) :
    (gap a b).Ok (x-y) := by
  change (↑(a.lo - b.hi):ℝ) ≤ S*(x-y) ∧ (S:ℝ)*(x-y) ≤ ↑(a.hi - b.lo)
  have h0 := mul_le_mul_of_nonneg_left h Spos.le
  have hu : b.lo ≤ a.hi := by exact_mod_cast hb.1.trans (h0.trans ha.2)
  rw [Nat.cast_sub hu,mul_sub]
  refine ⟨?_,sub_le_sub ha.2 hb.1⟩
  rcases le_total b.hi a.lo with hl|hl
  · rw [Nat.cast_sub hl]
    exact sub_le_sub ha.1 hb.2
  rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero]
  exact sub_nonneg.mpr h0

lemma quotient_ok (ha : a.Ok x) (hb : b.Ok y) (hp : 0 < b.lo) :
    (quotient a b).Ok (x/y) := by
  have hy := hb.pos hp
  have hhi := (mul_pos Spos hy).trans_le hb.2
  have hl := flo (a.lo*S) b.hi
  have hu := cei (a.hi*S) b.lo hp
  rw [Nat.cast_mul] at hl hu
  rw [I.Ok,← mul_div_assoc,le_div_iff₀ hy,div_le_iff₀ hy]
  constructor
  · have h := (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (a.lo*S / b.hi))).trans
      (hl.trans (mul_le_mul_of_nonneg_right ha.1 Spos.le))
    apply le_of_mul_le_mul_right _ Spos
    rw [mul_assoc,mul_comm y]
    exact h
  · have h := (mul_le_mul_of_nonneg_right ha.2 Spos.le).trans
      (hu.trans (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg (up (a.hi*S) b.lo))))
    apply le_of_mul_le_mul_right _ Spos
    rw [mul_assoc _ y,mul_comm y]
    exact h

lemma widen_ok {e : ℕ} {d : ℝ} (ha : a.Ok x) (hd : 0 ≤ d) (hb : (S:ℝ)*d ≤ e)
    (h : d ≤ x) : (widen a e).Ok (x-d) ∧ (widen a e).Ok (x+d) := by
  have hp : (⟨0,e⟩ : I).Ok d := ⟨by simp only [Nat.cast_zero]; exact mul_nonneg Spos.le hd,hb⟩
  have hv := gap_ok ha hp h
  have hw := ha.add hp
  have hh : (S:ℝ)*(x-d) ≤ (S:ℝ)*(x+d) :=
    mul_le_mul_of_nonneg_left (by linarith) Spos.le
  exact ⟨⟨hv.1,hh.trans hw.2⟩,⟨hv.1.trans hh,hw.2⟩⟩

lemma widened_log {e : ℕ} {d : ℝ} (hx : a.LogOK x) (hy : a.LogOK y) (hxy : x ≤ y)
    (hh : 0 ≤ d) (hd : (S:ℝ)*d ≤ e) (he : pad a e ≤ a.lo) :
    (widen a (pad a e)).LogOK (x-(d+(y-x))) ∧
    (widen a (pad a e)).LogOK (x+(d+(y-x))) := by
  have ha : a.Ok (x+1) := hx
  have hb : a.Ok (y+1) := hy
  have hle : a.lo ≤ a.hi := by exact_mod_cast ha.1.trans ha.2
  have hu : (S:ℝ)*(d+(y-x)) ≤ pad a e := by
    change (S:ℝ)*(d+(y-x)) ≤ ((↑(a.hi-a.lo+e)):ℝ)
    rw [Nat.cast_add,Nat.cast_sub hle]
    linarith only [ha.1,hb.2,hd]
  have hlo := le_of_mul_le_mul_left (hu.trans ((Nat.cast_le.mpr he).trans ha.1)) Spos
  rw [I.LogOK,I.LogOK,show x-(d+(y-x))+1 = x+1-(d+(y-x)) by ring,
    show x+(d+(y-x))+1 = x+1+(d+(y-x)) by ring]
  exact widen_ok ha (add_nonneg hh (sub_nonneg.mpr hxy)) hu hlo

end Whole.Grid.K.Z
