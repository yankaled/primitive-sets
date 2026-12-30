import KProof
import KZeta

/-! The unsigned binomial weights and the exact even-minus-odd
decomposition of the 400-step Euler transform. -/
noncomputable section
set_option exponentiation.threshold 1000
open Real Finset
namespace Whole.Grid.K.Z

lemma choose_eq (n : ℕ) : choose n = Nat.choose 400 n := by
  induction n with
  | zero => rw [Nat.choose_zero_right]; rfl
  | succ n ih =>
    change choose n * (400-n) / (n+1) = _
    rw [ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos n)]

lemma tail_eq (n : ℕ) : tail n = 2^400 - ∑ r ∈ range n, Nat.choose 400 r := by
  induction n with
  | zero => rw [sum_range_zero,Nat.sub_zero]; rfl
  | succ n ih =>
    change tail n - choose n = _
    rw [ih,choose_eq,sum_range_succ,Nat.sub_sub]

lemma tail_real {r : ℕ} (hr : r < 400) :
    (tail (r+1):ℝ) / 2^400 = etaTail 400 r := by
  have hb : (∑ i ∈ range (r+1), Nat.choose 400 i) ≤ 2^400 :=
    (sum_le_sum_of_subset (t := range (400+1)) (range_mono (show r+1 ≤ 400+1 by omega))).trans_eq
      (Nat.sum_range_choose 400)
  rw [tail_eq,Nat.cast_sub hb,etaTail,sub_div]
  push_cast
  norm_num

lemma tail_le (r : ℕ) : (tail r:ℝ) / 2^400 ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact_mod_cast (show tail r ≤ 2^400 by rw [tail_eq]; exact Nat.sub_le _ _)

def entry (s : ℝ) (r : ℕ) : ℝ :=
  ((r:ℝ)+1)^(-s) * ((tail (r+1):ℝ)/2^400)

lemma entry_nn (s : ℝ) (r : ℕ) : 0 ≤ entry s r := by unfold entry; positivity

lemma idx_eq (r b : ℕ) : idx r b = 2*r+b := rfl

lemma pair_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ _ (2*n+1),sum_range_succ,ih,sum_range_succ]
    ring

lemma decompose (s : ℝ) : etaSum s 400 =
    (∑ i ∈ range 200, entry s (idx i 0)) - ∑ i ∈ range 200, entry s (idx i 1) := by
  rw [etaSum_weights,pair_sum _ 200,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [idx_eq,idx_eq,add_zero,entry,entry,tail_real (by omega : 2*i < 400),
    tail_real (by omega : 2*i+1 < 400),etaWeight,etaWeight,pow_succ,pow_mul]
  norm_num
  ring

lemma stop_spec (k : ℕ) :
    stop k ≤ 200 ∧ (stop k < 200 → stop k = 2^(239/k)) := by
  unfold stop
  dsimp only
  cases h : Nat.ble (Nat.pow 2 (Nat.div 239 k)) 200 with
  | true => exact ⟨Nat.ble_eq.mp h, fun _ => rfl⟩
  | false => exact ⟨le_rfl, fun h => (lt_irrefl _ h).elim⟩

lemma omitted {s : ℝ} (hs : 1 ≤ s) {k : ℕ} (hk : 1 ≤ k) (b : ℕ)
    {i : ℕ} (hi : i ∈ Ico (stop k) 200) :
    entry (k*s) (idx i b) ≤ 1/(2:ℝ)^240 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have hd := (stop_spec k).2 (hl.trans_lt hu)
  have hp : 2^(239/k+1) ≤ idx i b + 1 := by
    rw [pow_succ,← hd,idx_eq]
    omega
  have hpow : (2:ℕ)^240 ≤ (idx i b+1)^k := by
    have t := Nat.lt_mul_div_succ 239 hk
    rw [Nat.mul_comm k] at t
    refine (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) t).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp k
  have h : (2:ℝ)^240 ≤ ((idx i b:ℝ)+1)^k := by exact_mod_cast hpow
  rw [entry]
  apply (mul_le_of_le_one_right (by positivity) (tail_le _)).trans
  rw [Real.rpow_neg (by positivity : 0 ≤ (idx i b:ℝ)+1),← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply h.trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hs)

lemma omitted_sum {s : ℝ} (hs : 1 ≤ s) {k : ℕ} (hk : 1 ≤ k) (b : ℕ) :
    let r := ∑ i ∈ Ico (stop k) 200, entry (k*s) (idx i b)
    0 ≤ r ∧ r ≤ 400/(2:ℝ)^240 := by
  refine ⟨sum_nonneg (fun _ _ => entry_nn _ _),?_⟩
  apply (sum_le_sum (fun i hi => omitted hs hk b hi)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show 200 - stop k ≤ 400 by omega))
    (by positivity)

end Whole.Grid.K.Z
