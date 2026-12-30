import KZRows

noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
open Real
namespace Whole.Grid.K.Z
variable {v : I} {s : ℝ}

lemma all_true {f : ℕ → Bool} {n : ℕ} (he : all f n = true) (k : ℕ) (hk : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (all f n && f n) = true at he
    rw [Bool.and_eq_true] at he
    obtain ⟨hl,hu⟩ := he
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|h
    · exact hu
    exact ih hl h

lemma value_ok (ee : ExpWorks) (el : LogWorks) (hv : v.Ok s) (hs : 1 ≤ s)
    {k e : ℕ} (hk : 1 ≤ k) (hks : 1 < (k:ℝ)*s) {d : ℝ}
    (hd : 0 ≤ d) (hex : (S:ℝ)*d ≤ e) (h : valid v k e = true) :
    (value v k e).LogOK (lowerLog (k*s)-(d+logGap (k*s))) ∧
    (value v k e).LogOK (lowerLog (k*s)+(d+logGap (k*s))) := by
  have he : (1 ≤ (denominator v k).lo ∧ S ≤ 2*(ratio v k).lo) ∧
      pad (logOne (ratio v k)) e ≤ (logOne (ratio v k)).lo := by
    simpa only [valid,Bool.and_eq_true,Nat.ble_eq] using h
  have hden := denominator_ok ee el hv hks
  obtain ⟨h0,h1⟩ := numerator_ok ee el hv hs hk hks
  have hp : 0 < (denominator v k).lo := he.1.1
  have hl := el (quotient_ok h0 hden hp) he.1.2
  have hu := el (quotient_ok h1 hden hp) he.1.2
  obtain ⟨ha,hb⟩ := eta_log_bounds hks (by decide : 0 < 400)
  exact widened_log hl hu (ha.trans hb) hd hex he.2

lemma extra_ok (ee : ExpWorks) (k : ℕ) :
    (S:ℝ) * (3*k*Real.exp (-120)) ≤ extra k := by
  have h := unit_ok.smul 120
  rw [one_mul,Nat.cast_ofNat] at h
  have hp := (ee h).2
  change (S:ℝ)*(3*k*Real.exp (-120)) ≤ (↑((3*k)*(negExp (unit.smul 120)).hi):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

lemma pole_ok (ee : ExpWorks) (el : LogWorks) (he : poleValid = true)
    (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 224) :
    (pole k).LogOK (lowerLog k-(3*k*Real.exp (-120)+logGap k)) ∧
    (pole k).LogOK (lowerLog k+(3*k*Real.exp (-120)+logGap k)) := by
  have h : valid unit k (extra k) = true := by
    rw [poleValid] at he
    have hf := all_true he (k-2) (by omega)
    change valid unit (k-2+2) (extra (k-2+2)) = true at hf
    rwa [Nat.sub_add_cancel hl] at hf
  have hk : 1 < (k:ℝ)*1 := by rw [mul_one]; exact_mod_cast (show 1 < k by omega)
  have ht := value_ok ee el unit_ok le_rfl (show 1 ≤ k by omega) hk
    (by positivity) (extra_ok ee k) h
  rw [mul_one] at ht
  exact ht

lemma first_ok {n : ℕ} {t : I} (hn : n ≤ 4200) (ht : t.Ok (time ((n:ℤ)-5880))) :
    (first n t).LogOK (-((↑((n:ℤ)-5880):ℝ)/14)-time ((n:ℤ)-5880)) ∧
    (first n t).LogOK (-((↑((n:ℤ)-5880):ℝ)/14)+time ((n:ℤ)-5880)) := by
  let i : ℤ := (n:ℤ)-5880
  have hi : i ≤ 0 := by unfold i; omega
  have hm : (i:ℝ) ≤ 0 := by exact_mod_cast hi
  have hi' : (↑(5880-n:ℕ):ℝ) = -(i:ℝ) := by
    unfold i
    rw [Nat.cast_sub (show n ≤ 5880 by omega)]
    push_cast
    ring
  have hc : (unit.add ((unit.smul (5880-n)).div 14)).Ok (1 + -((i:ℝ)/14)) := by
    have h := unit_ok.add ((unit_ok.smul (5880-n)).div 14 (by decide))
    rw [one_mul,hi',neg_div,Nat.cast_ofNat] at h
    exact h
  have hle : time i ≤ 1 + -((i:ℝ)/14) := by
    exact (Real.exp_le_one_iff.mpr (by linarith : (i:ℝ)/14 ≤ 0)).trans (by linarith)
  have h := widen_ok hc (pos_time i).le ht.2 hle
  rw [add_comm (1:ℝ),add_sub_right_comm,add_right_comm _ 1] at h
  exact h

lemma logs_aux (ee : ExpWorks) (el : LogWorks) {n : ℕ} {t : I}
    (ht : t.Ok (time ((n:ℤ)-5880))) (he : logValid n t = true)
    (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 224) :
    (logs n t k).LogOK (base ((n:ℤ)-5880) k - spread ((n:ℤ)-5880) k) ∧
    (logs n t k).LogOK (base ((n:ℤ)-5880) k + spread ((n:ℤ)-5880) k) := by
  rw [logValid] at he
  rw [logs,base,spread]
  by_cases hn : n ≤ 4200
  · have hm : (n:ℤ)-5880 ≤ -1680 := by omega
    rw [Nat.ble_eq.mpr hn,cond_true] at he ⊢
    rw [if_pos hm,if_pos hm]
    by_cases hk : k = 1
    · rw [if_pos hk,if_pos hk,hk]
      exact first_ok hn ht
    rw [if_neg hk,if_neg hk,show Nat.ble k 1 = false by
      exact Bool.eq_false_iff.mpr (fun h => hk (by have := Nat.ble_eq.mp h; omega))]
    exact pole_ok ee el he k (by omega) hu
  have hm : ¬ (n:ℤ)-5880 ≤ -1680 := by omega
  rw [show Nat.ble n 4200 = false by exact Bool.eq_false_iff.mpr (fun h => hn (Nat.ble_eq.mp h)),
    cond_false] at he ⊢
  rw [if_neg hm,if_neg hm]
  have hv := all_true he (k-1) (by omega)
  change valid (unit.add t) (k-1+1) 0 = true at hv
  rw [Nat.sub_add_cancel hl] at hv
  have hp := lt_add_of_pos_right (1:ℝ) (pos_time ((n:ℤ)-5880))
  have ht' := value_ok ee el (unit_ok.add ht) hp.le hl (scaled_gt hp hl) (d:=0)
    le_rfl (by simp) hv
  rw [zero_add] at ht'
  exact ht'

end Whole.Grid.K.Z
