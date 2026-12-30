import KPrefixPower
import KPrefixShift

/-! On the pole range the coefficient of rank one is strictly positive
after subtracting the shift. The clipped recurrence then obeys the exact
convolution from KPrefixShift. The remaining exponential weight is enclosed
in a common interval before applying the moment estimates. -/
namespace Whole.Grid.K
open Finset Real
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

private theorem weighted {a b : I} {w x : ℕ → ℝ} {s : Finset ℕ}
    (ha : a.Ok (∑ n ∈ s, w n)) (hb : ∀ n ∈ s, b.Ok (x n))
    (hw : ∀ n ∈ s, 0 ≤ w n) : (a.mul b).Ok (∑ n ∈ s, w n * x n) := by
  have h₁ : (∑ n ∈ s, w n) * (b.lo:ℝ) ≤ S * ∑ n ∈ s, w n * x n := by
    rw [sum_mul,Finset.mul_sum]
    exact sum_le_sum fun n hn => by
      rw [mul_left_comm (S:ℝ)]
      exact mul_le_mul_of_nonneg_left (hb n hn).1 (hw n hn)
  have h₂ : (S:ℝ)*(∑ n ∈ s, w n * x n) ≤ (∑ n ∈ s, w n) * (b.hi:ℝ) := by
    rw [sum_mul,Finset.mul_sum]
    exact sum_le_sum fun n hn => by
      rw [mul_left_comm (S:ℝ)]
      exact mul_le_mul_of_nonneg_left (hb n hn).2 (hw n hn)
  have h₃ := mul_le_mul_of_nonneg_right ha.1 (Nat.cast_nonneg b.lo)
  have h₄ := mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg b.hi)
  have hf := flo (a.lo * b.lo) S
  have hc := cei (a.hi * b.hi) S S_pos
  rw [Nat.cast_mul] at hf hc
  change (↑(a.lo*b.lo/S):ℝ) ≤ (S:ℝ)*_ ∧ (S:ℝ)*_ ≤ ↑(up (a.hi*b.hi) S)
  constructor
  · apply le_of_mul_le_mul_right _ Spos
    linarith only [hf,h₃,mul_le_mul_of_nonneg_left h₁ Spos.le]
  · apply le_of_mul_le_mul_right _ Spos
    linarith only [hc,h₄,mul_le_mul_of_nonneg_left h₂ Spos.le]

private theorem prefixSum_ok {f : ℕ → I} {v : ℕ → ℝ} {n : ℕ}
    (h : ∀ k : ℕ, k < n → (f k).Ok (v k)) :
    (prefixSum f n).Ok (∑ k ∈ range n, v k) := by
  induction n with
  | zero =>
    rw [range_zero,sum_empty]
    change (I.mk 0 0).Ok 0
    simp [I.Ok]
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih (fun k hk => h k (by omega))).add (h n (by omega))

private theorem clip_shift {x a : ℝ} (ha : 0 ≤ a) (h : 0 < max 0 (x-a)) :
    max 0 x = max 0 (x-a) + a := by
  have hx : 0 < x-a := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [max_eq_right (by linarith : 0 ≤ x),max_eq_right hx.le,sub_add_cancel]

noncomputable def endPower (m : ℕ) (s : ℝ) (i : ℤ) (a : ℕ) :=
  max 0 (approxPower m i a + s * mobRadius (a+1) (spread i))

variable {m : ℕ} {l mom : ℕ → I} {t : I} {h : ℝ}

theorem prefix_series (hm : Small.Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l k).LogOK (base (-1680) k - spread (-1680) k) ∧
      (l k).LogOK (base (-1680) k + spread (-1680) k))
    (ht : t.Ok (time (-1680))) (hvalid : prefixValid m l t = true)
    {n : ℕ} (hn : n ≤ 4200) {s : ℝ} (hs : s = -1 ∨ s = 1) (j : ℕ) :
    series (endPower m s ((n:ℤ)-5880)) j =
      shiftSum (polePower m n s) (poleShift n) j := by
  have h₁ : 0 < (rankQ m l (prefixPrime t) 1).lo := Nat.ble_eq.mp hvalid
  have h₂ : 0 < polePower m n s 0 := (polePower_ok hm hl ht hn hs 0).pos h₁
  apply series_shift
  · simp only [endPower,polePower] at h₂ ⊢
    have hnn : 0 ≤ poleShift n := div_nonneg (Nat.cast_nonneg (4200-n)) (by norm_num)
    exact clip_shift hnn h₂
  · intro k
    simp only [endPower,polePower,if_neg (Nat.succ_ne_zero k),sub_zero]

theorem prefix_endpoint (hm : Small.Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l k).LogOK (base (-1680) k - spread (-1680) k) ∧
      (l k).LogOK (base (-1680) k + spread (-1680) k))
    (ht : t.Ok (time (-1680)))
    (hmom : ∀ k : ℕ, k ≤ 128 → (mom k).Ok
      (∑ n ∈ range 4201, (time ((n:ℤ)-5880)/14) * momentPart (poleShift n) k))
    (hvalid : prefixValid m l t = true) (hh0 : 0 ≤ h) (hh5 : h ≤ 5)
    {s : ℝ} (hs : s = -1 ∨ s = 1) (j : ℕ) (hj : j ≤ 128) :
    (prefixRank m l t mom j).Ok (∑ n ∈ range 4201,
      elem h ((n:ℤ)-5880) * series (endPower m s ((n:ℤ)-5880)) j) := by
  have he : (∑ n ∈ range 4201, elem h ((n:ℤ)-5880) * series (endPower m s ((n:ℤ)-5880)) j) =
      ∑ k ∈ range (j+1), ∑ n ∈ range 4201,
      (time ((n:ℤ)-5880)/14 * momentPart (poleShift n) k) *
      (exp (-(h*time ((n:ℤ)-5880))) * series (polePower m n s) (j-k)) := by
    rw [sum_comm (s:=range (j+1))]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ≤ 4200 := Nat.le_of_lt_succ (mem_range.mp hn)
    rw [prefix_series hm hl ht hvalid hn' hs j,shiftSum,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold elem
    ring
  rw [he]
  apply prefixSum_ok
  intro k hk
  refine weighted (hmom k (by omega)) ?_ ?_
  · intro n hn
    have hn' : n ≤ 4200 := Nat.le_of_lt_succ (mem_range.mp hn)
    have hp := pos_time ((n:ℤ)-5880)
    have hw := prefixFactor_ok ht (mul_nonneg hh0 hp.le)
      (mul_le_mul hh5 (pole_time hn') hp.le (by norm_num))
    exact hw.mul (rankSeq_ok (q:=rankQ m l (prefixPrime t))
      (f:=polePower m n s) (polePower_ok hm hl ht hn' hs) (j-k))
  · intro n _
    exact mul_nonneg (div_nonneg (pos_time _).le (by norm_num))
      (by unfold momentPart poleShift; positivity)

theorem prefix_ok (hm : Small.Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l k).LogOK (base (-1680) k - spread (-1680) k) ∧
      (l k).LogOK (base (-1680) k + spread (-1680) k))
    (ht : t.Ok (time (-1680)))
    (hmom : ∀ k : ℕ, k ≤ 128 → (mom k).Ok
      (∑ n ∈ range 4201, (time ((n:ℤ)-5880)/14) *
        ((((4200-n:ℕ):ℝ)/14)^k / (k.factorial:ℝ))))
    (hvalid : prefixValid m l t = true) (hh0 : 0 ≤ h) (hh5 : h ≤ 5) (j : ℕ) (hj : j ≤ 128) :
    (prefixRank m l t mom j).Ok (∑ n ∈ range 4201,
      elem h ((n:ℤ)-5880) * series (lowerPower m ((n:ℤ)-5880)) j) ∧
    (prefixRank m l t mom j).Ok (∑ n ∈ range 4201,
      elem h ((n:ℤ)-5880) * series (upperPower m ((n:ℤ)-5880)) j) := by
  have hlower (i : ℤ) : endPower m (-1) i = lowerPower m i := by
    funext a
    simp only [endPower,lowerPower,neg_one_mul,sub_eq_add_neg]
  have hupper (i : ℤ) : endPower m 1 i = upperPower m i := by
    funext a
    simp only [endPower,upperPower,one_mul]
  constructor
  · simpa only [hlower] using
      prefix_endpoint hm hl ht hmom hvalid hh0 hh5 (s:= -1) (Or.inl rfl) j hj
  · simpa only [hupper] using
      prefix_endpoint hm hl ht hmom hvalid hh0 hh5 (s:=1) (Or.inr rfl) j hj

end Whole.Grid.K
