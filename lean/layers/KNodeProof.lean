import KExpProof
import KZBox
import KCover

noncomputable section
open Real Finset
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000
namespace Whole.Grid.K

lemma boundInv :
    (List.range 84).all (fun k => Nat.ble 1 (forward (5881+k)).lo) = true := by
  decide +kernel

lemma node_ok {n : ℕ} (hn : n < 5965) : (node n).Ok (time ((n:ℤ)-5880)) := by
  rw [node,time]
  push_cast
  by_cases h : n ≤ 5880
  · rw [Nat.ble_eq.mpr h,cond_true]
    have h0 := (unit_ok.smul (5880-n)).div 14 (by decide)
    rw [one_mul,Nat.cast_sub h,Nat.cast_ofNat,Nat.cast_ofNat] at h0
    rw [show ((n:ℝ)-5880)/14 = -((5880-(n:ℝ))/14) by ring]
    exact negExp_ok h0
  rw [show Nat.ble n 5880 = false from Bool.eq_false_iff.mpr (fun e => h (Nat.ble_eq.mp e)),cond_false]
  have h0 := (unit_ok.smul (n-5880)).div 14 (by decide)
  rw [one_mul,Nat.cast_sub (show 5880 ≤ n by omega),Nat.cast_ofNat,Nat.cast_ofNat] at h0
  have hf : (forward n).Ok (exp (-(((n:ℝ)-5880)/14))) := negExp_ok h0
  have hp := Nat.ble_eq.mp (List.all_eq_true.mp boundInv (n-5881) (List.mem_range.mpr (by omega)))
  rw [show 5881+(n-5881) = n by omega] at hp
  have he := Z.quotient_ok unit_ok hf hp
  rw [Real.exp_neg,one_div,inv_inv] at he
  exact he

lemma weight_ok {t : I} {i : ℤ} (h : t.Ok (time i)) (k : ℕ) :
    (weight t (ht k)).Ok (elem ((ht k:ℝ)/100) i) := by
  have a := (h.smul (ht k)).div 100 (by decide)
  have b := h.div 14 (by decide)
  push_cast at a b
  rw [show time i*(ht k:ℝ)/100 = (ht k:ℝ)/100*time i by ring] at a
  exact b.mul (negExp_ok a)

lemma prime_ok {t : I} {i : ℤ} (h : t.Ok (time i)) (p : ℕ) (hp : p.Prime) :
    (prime t p).Ok ((p:ℝ)^(-(1+time i))) := by
  have a := unit_ok.smul p
  rw [one_mul] at a
  have hl : S ≤ 2*(unit.smul p).lo := by
    change S ≤ 2*(S*p)
    have := Nat.mul_le_mul_left S hp.one_lt.le
    omega
  have b := logOne_ok a hl
  unfold I.LogOK at b
  have c := Z.gap_ok b unit_ok (le_add_of_nonneg_left (Real.log_natCast_nonneg p))
  rw [add_sub_cancel_right] at c
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos : (0:ℝ)<p),mul_neg]
  exact negExp_ok (c.mul (unit_ok.add h))

lemma inside_ok {a b : I} {x : ℝ} (e : inside a b = true) (h : b.Ok x) : a.Ok x := by
  simp only [inside,Bool.and_eq_true,Nat.ble_eq] at e
  exact ⟨(Nat.cast_le.mpr e.1).trans h.1,h.2.trans (Nat.cast_le.mpr e.2)⟩

theorem metadata :
    (List.range 22).all (fun k =>
      Nat.beq (cm k) (Fixed.cutoff k) && Nat.beq (ht k) (Fixed.height k)
        && Nat.ble 73 (ht k) && Nat.ble (ht k) 465) = true := by decide +kernel

lemma lookup {k : ℕ} (hk : k < 22) :
    cm k = Fixed.cutoff k ∧ ht k = Fixed.height k ∧
    0.73 ≤ (ht k:ℝ)/100 ∧ (ht k:ℝ)/100 ≤ 4.65 := by
  have he := List.all_eq_true.mp metadata k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at he
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := he
  exact ⟨a,b,by norm_num; linarith [show (73:ℝ) ≤ ht k by exact_mod_cast c],
      by norm_num; linarith [show (ht k:ℝ) ≤ 465 by exact_mod_cast d]⟩
end Whole.Grid.K
