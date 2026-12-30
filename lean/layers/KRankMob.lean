import KRank
import KBasic

/-! Each signed term is a difference of two nonnegative terms.
The shifted logarithm appears on the side prescribed by the Möbius sign. -/
namespace Whole.Grid.K
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000
open Finset

def rankCode (d : ℕ) : Prop :=
  (rankMu d = 0 ∧ ArithmeticFunction.moebius d = 0) ∨
  (rankMu d = 1 ∧ ArithmeticFunction.moebius d = 1) ∨
  (rankMu d = 2 ∧ ArithmeticFunction.moebius d = -1)

instance (d : ℕ) : Decidable (rankCode d) := by unfold rankCode; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem rankCodes : (List.range 225).all (fun d => decide (rankCode d)) = true := by
  decide +kernel

theorem rankMu_ok {d : ℕ} (h : d ≤ 224) : rankCode d :=
  of_decide_eq_true (List.all_eq_true.mp rankCodes d (List.mem_range.mpr (by omega)))

def rankDiff (a b : I) (x : ℝ) : Prop := ∃ u v : ℝ, a.Ok u ∧ b.Ok v ∧ u-v=x

theorem rankDiff.add {a b c d : I} {x y : ℝ} (h : rankDiff a b x)
    (h' : rankDiff c d y) : rankDiff (a.add c) (b.add d) (x+y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := h
  obtain ⟨s,t,hc,hd,rfl⟩ := h'
  exact ⟨u+s,v+t,ha.add hc,hb.add hd,by ring⟩

theorem rankDiff.div {a b : I} {x : ℝ} (h : rankDiff a b x)
    {n : ℕ} (hn : 0 < n) : rankDiff (a.div n) (b.div n) (x/n) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := h
  exact ⟨u/n,v/n,ha.div n hn,hb.div n hn,(sub_div _ _ _).symm⟩

theorem rankDiff.minus {a b c : I} {x y : ℝ} (h : rankDiff a b x)
    (hc : c.Ok y) : rankDiff a (b.add c) (x-y) := by
  obtain ⟨u,v,ha,hb,rfl⟩ := h
  exact ⟨u,v+y,ha,hb.add hc,by ring⟩

theorem rankDiff.zero : rankDiff ⟨0,0⟩ ⟨0,0⟩ 0 := by
  have h : (I.mk 0 0).Ok 0 := by simp [I.Ok]
  exact ⟨0,0,h,h,sub_zero _⟩

theorem rankLog_sign {a : I} {v e t : ℝ}
    (h : a.LogOK (v-e) ∧ a.LogOK (v+e)) (ht : t = -1 ∨ t = 1) :
    a.LogOK (v+t*e) ∧ a.LogOK (v-t*e) := by
  rcases ht with rfl|rfl
  · simpa only [neg_one_mul,sub_neg_eq_add,sub_eq_add_neg,neg_neg] using h
  · simpa only [one_mul] using And.intro h.2 h.1

theorem rankTerm_ok {l : ℕ → I} {k d : ℕ} {v e t : ℝ} (hd : 1 ≤ d) (hu : d ≤ 224)
    (h : (l (d*k)).LogOK (v-e) ∧ (l (d*k)).LogOK (v+e)) (ht : t = -1 ∨ t = 1) :
    rankDiff (rankTerm l k 1 d) (rankTerm l k 2 d)
      ((ArithmeticFunction.moebius d:ℝ)*v/d + t * (|(ArithmeticFunction.moebius d:ℝ)| * e/d)) := by
  obtain ⟨h₁,h₂⟩ := rankLog_sign h ht
  rw [← mul_div_assoc,← add_div]
  rcases rankMu_ok hu with ⟨h₃,h₄⟩|⟨h₃,h₄⟩|⟨h₃,h₄⟩
  · simp only [rankTerm,h₃,h₄,Nat.cast_zero,Int.cast_zero,zero_mul,abs_zero,mul_zero,
      add_zero,zero_div]
    exact rankDiff.zero
  · rw [h₄,Int.cast_one,abs_one,one_mul,one_mul]
    simp only [rankTerm,h₃]
    have hd' : rankDiff (l (d*k)) unit (v + t*e) :=
      ⟨_,_,h₁,unit_ok,add_sub_cancel_right _ _⟩
    exact hd'.div hd
  · rw [h₄,Int.cast_neg,Int.cast_one,abs_neg,abs_one,one_mul,neg_one_mul]
    simp only [rankTerm,h₃]
    have hd' : rankDiff unit (l (d*k)) (-v + t*e) :=
      ⟨1,(v-t*e)+1,unit_ok,h₂,by ring⟩
    exact hd'.div hd

private def partialMob (l : ℕ → I) (k sign n : ℕ) : I :=
  Nat.rec (motive := fun _ => I) ⟨0,0⟩
    (fun j z => z.add (rankTerm l k sign (Nat.succ j))) n

theorem rankMob_ok {l : ℕ → I} {i : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hl : ∀ d : ℕ, 1 ≤ d → d ≤ 224 →
      (l d).LogOK (base i d - spread i d) ∧ (l d).LogOK (base i d + spread i d))
    {t : ℝ} (ht : t = -1 ∨ t = 1) :
    rankDiff (rankMob l k 1) (rankMob l k 2)
      (mobEval k (base i) + t * mobWidth k (spread i)) := by
  rw [mobEval,mobWidth,Finset.mul_sum,← sum_add_distrib]
  suffices ∀ n : ℕ, n ≤ 224/k → rankDiff (partialMob l k 1 n) (partialMob l k 2 n)
      (∑ d ∈ Icc 1 n, ((ArithmeticFunction.moebius d:ℝ)*base i (d*k)/d +
        t * (|(ArithmeticFunction.moebius d:ℝ)| * spread i (d*k)/d))) from this _ le_rfl
  intro n hn
  induction n with
  | zero =>
    rw [show Icc 1 (0:ℕ) = ∅ by decide,sum_empty]
    exact rankDiff.zero
  | succ n ih =>
    have hu := (Nat.mul_le_mul_right k hn).trans (Nat.div_mul_le_self 224 k)
    have hu' : n+1 ≤ 224 := (Nat.le_mul_of_pos_right (n+1) hk).trans hu
    rw [sum_Icc_succ_top (by omega)]
    exact (ih (by omega)).add (rankTerm_ok (Nat.succ_pos _) hu'
      (hl ((n+1)*k) (Nat.mul_pos (Nat.succ_pos _) hk) hu) ht)

end Whole.Grid.K
