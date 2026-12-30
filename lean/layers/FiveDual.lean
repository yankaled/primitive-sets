import FiveDualWeights
import LargeCutoffs
import Mathlib.NumberTheory.Chebyshev

/-! Floor inequalities on the fundamental period follow by rounding to the
nearest discontinuity on the correct side. The total coefficient identity
then supplies the inequality for every argument. -/
noncomputable section
open Real Finset
namespace Whole.Five.Dual

variable {n : ℕ} {u v : Vec} {x : ℝ}

def F (w : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Icc 1 n, w i * (⌊(i:ℝ)*x⌋₊:ℝ)

private theorem pos_iff {i : ℕ} (hi : i ∈ Icc 1 n) : 0 < (i:ℝ) :=
  by exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1)

theorem low_unit (hn : 0 < n) (hu : valid u n) (hv : valid v n)
    (hl : lower u v n) (hx : 0 ≤ x) (h1 : x < 1) :
    F (weight u v) n x ≤ den*n*x := by
  let d (i : ℕ) := ⌊(i:ℝ)*x⌋₊
  have he : (Icc 1 n).Nonempty := ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image (Icc 1 n) (fun i => (d i:ℝ)/i) he
  have hk' := pos_iff hk
  let j := d k
  have hj : (j:ℝ) ≤ k*x := Nat.floor_le (by positivity)
  have hj' : j ≤ k := by exact_mod_cast (hj.trans (mul_le_of_le_one_right hk'.le h1.le))
  have hrow := Nat.cast_le (α:=ℝ) |>.mpr (hl k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 j hj')
  push_cast only [Nat.cast_mul,Nat.cast_add] at hrow
  have heq (i : ℕ) (hi : i ∈ Icc 1 n) : d i = i*j/k := by
    have hi' := pos_iff hi
    have h₁ : (d i:ℝ)*k ≤ (j:ℝ)*i := (div_le_div_iff₀ hi' hk').mp (hmax i hi)
    have h₂ := (Nat.lt_floor_add_one ((i:ℝ)*x))
    change _ < (d i:ℝ)+1 at h₂
    have h₃ : (i:ℝ)*j < ((d i:ℝ)+1)*k := by
      linarith only [mul_le_mul_of_nonneg_left hj hi'.le,mul_lt_mul_of_pos_right h₂ hk']
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le (show 0 < k from (mem_Icc.mp hk).1)).mpr
      rw [mul_comm i j]
      exact_mod_cast h₁
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (show 0 < k from (mem_Icc.mp hk).1)).mpr
      exact_mod_cast h₃
  have he' : F (weight u v) n x =
      (dot u (fun i => i*j/k):ℝ) - (dot v (fun i => i*j/k):ℝ) := by
    rw [← weight_sum hu hv]
    exact sum_congr rfl fun i hi => by change _ * (d i:ℝ) = _; rw [heq i hi]
  rw [he']
  apply le_of_mul_le_mul_left _ hk'
  linarith only [hrow,mul_le_mul_of_nonneg_left hj (show 0 ≤ (den:ℝ)*n by positivity)]

theorem high_unit (hn : 0 < n) (hu : valid u n) (hv : valid v n)
    (hl : upper u v n) (hx : 0 ≤ x) (h1 : x < 1) (hbig : 1 ≤ (n:ℝ)*x) :
    den*n*x ≤ F (weight u v) n x := by
  let d (i : ℕ) := ⌊(i:ℝ)*x⌋₊
  have he : (Icc 1 n).Nonempty := ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image (Icc 1 n) (fun i => ((d i:ℝ)+1)/i) he
  have hk' := pos_iff hk
  let j := d k+1
  have hj : (k:ℝ)*x < j := by
    simp only [j,Nat.cast_add,Nat.cast_one,d]
    exact Nat.lt_floor_add_one _
  have hj' : j ≤ k := Nat.succ_le_of_lt
    ((Nat.floor_lt (by positivity : 0 ≤ (k:ℝ)*x)).mpr (mul_lt_of_lt_one_right hk' h1))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hjk : k < n*j := by
    have h' : (k:ℝ) < n*(j:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hbig hk'.le,mul_lt_mul_of_pos_left hj hn']
    exact_mod_cast h'
  have hrow := Nat.cast_le (α:=ℝ) |>.mpr (hl k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 j hj' hjk)
  push_cast only [Nat.cast_mul,Nat.cast_add] at hrow
  have heq (i : ℕ) (hi : i ∈ Icc 1 n) : d i = (i*j-1)/k := by
    have hi' := pos_iff hi
    have h₁ : (j:ℝ)*i ≤ ((d i:ℝ)+1)*k := by
      simp only [j,Nat.cast_add,Nat.cast_one]
      exact (div_le_div_iff₀ hk' hi').mp (hmin i hi)
    have h₂ : (d i:ℝ) ≤ i*x := Nat.floor_le (by positivity)
    have h₃ : (d i:ℝ)*k < (i:ℝ)*j := by
      linarith only [mul_lt_mul_of_pos_left hj hi',mul_le_mul_of_nonneg_right h₂ hk'.le]
    have h₄ : d i*k < i*j := by exact_mod_cast h₃
    have h₅ : i*j ≤ (d i+1)*k := by rw [mul_comm i j]; exact_mod_cast h₁
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le (show 0 < k from (mem_Icc.mp hk).1)).mpr
      omega
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (show 0 < k from (mem_Icc.mp hk).1)).mpr
      change i*j-1 < (d i+1)*k
      omega
  have he' : F (weight u v) n x =
      (dot u (fun i => (i*j-1)/k):ℝ) - (dot v (fun i => (i*j-1)/k):ℝ) := by
    rw [← weight_sum hu hv]
    exact sum_congr rfl fun i hi => by change _ * (d i:ℝ) = _; rw [heq i hi]
  rw [he']
  apply le_of_mul_le_mul_left _ hk'
  linarith only [hrow,mul_le_mul_of_nonneg_left hj.le (show 0 ≤ (den:ℝ)*n by positivity)]

theorem periodic {w : ℕ → ℝ} (h : ∑ i ∈ Icc 1 n, w i * i = (den:ℝ)*n)
    (hx : 0 ≤ x) (a : ℕ) :
    F w n (x+a) = F w n x + den*n*(a:ℝ) := by
  unfold F
  rw [← h,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,← Nat.cast_mul,Nat.floor_add_natCast (by positivity)]
  push_cast
  ring

theorem low_all (hn : 0 < n) (hu : valid u n) (hv : valid v n)
    (hl : lower u v n) (ht : dot u id = den*n + dot v id) (hx : 0 ≤ x) :
    F (weight u v) n x ≤ den*n*x := by
  set y := x - ⌊x⌋₊
  have hy : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hx)
  have hy' : y < 1 := by unfold y; linarith [Nat.lt_floor_add_one x]
  have h := periodic (weight_total hu hv ht) hy ⌊x⌋₊
  rw [show y+⌊x⌋₊ = x by unfold y; ring] at h
  rw [h]
  have hl' := low_unit hn hu hv hl hy hy'
  unfold y at *
  linarith

theorem high_all (hn : 0 < n) (hu : valid u n) (hv : valid v n)
    (hl : upper u v n) (ht : dot u id = den*n + dot v id) (hx : 0 ≤ x)
    (hbig : 1 ≤ (n:ℝ)*x) :
    den*n*x ≤ F (weight u v) n x + (if 1 ≤ x then (den:ℝ) else 0) := by
  by_cases h1 : x < 1
  · rw [if_neg h1.not_ge,add_zero]
    exact high_unit hn hu hv hl hx h1 hbig
  rw [if_pos (le_of_not_gt h1)]
  set y := x - ⌊x⌋₊
  have hy : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le hx)
  have hy' : y < 1 := by unfold y; linarith [Nat.lt_floor_add_one x]
  have h := periodic (weight_total hu hv ht) hy ⌊x⌋₊
  rw [show y+⌊x⌋₊ = x by unfold y; ring] at h
  rw [h]
  by_cases he : 1 ≤ (n:ℝ)*y
  · have hl' := high_unit hn hu hv hl hy hy' he
    unfold y at *
    linarith [den_pos]
  have hzero : F (weight u v) n y = 0 := by
    apply sum_eq_zero
    intro i hi
    have hni : (i:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hi).2
    have hlt := (mul_le_mul_of_nonneg_right hni hy).trans_lt (lt_of_not_ge he)
    simp [Nat.floor_eq_zero.mpr hlt]
  rw [hzero]
  have he' := mul_le_mul_of_nonneg_left (lt_of_not_ge he).le den_pos.le
  unfold y at he'
  linarith

end Whole.Five.Dual
end

/-! Fixed-point bounds for the logarithmic moments of the two witnesses. -/
noncomputable section
open Real Finset
namespace Whole.Five.Dual

def loJ (j : ℕ) := j * 693147
def hiJ (j : ℕ) := (j + 1) * 693148

def code (p j : ℕ) := 2^j ≤ p^16384 ∧ p^16384 < 2^(j+1)
instance (p j : ℕ) : Decidable (code p j) := by unfold code; infer_instance

theorem log_code {p j : ℕ} (hp : 0 < p) (hc : code p j) :
    (loJ j:ℝ) ≤ scale*log p ∧ (scale:ℝ)*log p ≤ hiJ j := by
  obtain ⟨ha,hb⟩ := hc
  have h1 : (2:ℝ)^(j) ≤ (p:ℝ)^16384 := by exact_mod_cast ha
  have h2 : (p:ℝ)^16384 ≤ (2:ℝ)^(j+1) := by exact_mod_cast hb.le
  have h3 : 0 < (p:ℝ) := by exact_mod_cast hp
  have H1 := Real.log_le_log (by positivity) h1
  have H2 := Real.log_le_log (by positivity) h2
  rw [log_pow, log_pow] at H1 H2
  have H3 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (j))
  have H4 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) (j+1))
  unfold loJ scale hiJ
  push_cast at H1 H2 H4 ⊢
  have hn' := Nat.cast_nonneg (α:=ℝ) (j)
  constructor <;> linarith only [H1,H2,H3,H4,hn']

def table : List ℕ :=
  [0, 0, 16384, 25968, 32768, 38042, 42352, 45995, 49152, 51936, 54426, 56679, 58736, 60628, 62379, 64010, 65536, 66968, 68320, 69598, 70810, 71963, 73063, 74114, 75120, 76084, 77012, 77904, 78763, 79593, 80394, 81169, 81920, 82647, 83352, 84038, 84704, 85351, 85982, 86596, 87194, 87778, 88347, 88903, 89447, 89978, 90498, 91006, 91504, 91991, 92468, 92937, 93396, 93846, 94288, 94721, 95147, 95566, 95977, 96381, 96778, 97169, 97553, 97931, 98304, 98670, 99031, 99386, 99736, 100082, 100422, 100757, 101088, 101414, 101735, 102052, 102366, 102675, 102980, 103281, 103578, 103872, 104162, 104448, 104731, 105011, 105287, 105561, 105831, 106098, 106362, 106623, 106882, 107137, 107390, 107640, 107888, 108132, 108375, 108615, 108852, 109088, 109321, 109551, 109780, 110006, 110230, 110452, 110672, 110889, 111105, 111319, 111531, 111741, 111950, 112156, 112361, 112564, 112765, 112964, 113162, 113358, 113553, 113746, 113937, 114127, 114315, 114502, 114688, 114871, 115054, 115235, 115415, 115593, 115770, 115946, 116120, 116294, 116466, 116636, 116806, 116974, 117141, 117307, 117472, 117635, 117798, 117959, 118119, 118278, 118436, 118594, 118750, 118905, 119059, 119212, 119364, 119515, 119665, 119814, 119962, 120109, 120256, 120401, 120546, 120689, 120832, 120974, 121115, 121256, 121395, 121534, 121671, 121808, 121945, 122080, 122215, 122349, 122482, 122614, 122746]

def idx (p : ℕ) := table.getD p 0
def bot (p : ℕ) := loJ (idx p)
def top (p : ℕ) := hiJ (idx p)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem log_table : (List.range 180).all (fun i => decide (code (i+1) (idx (i+1)))) = true := by
  decide +kernel

theorem log_idx {p : ℕ} (hp : 0 < p) (h : p ≤ 180) :
    (bot p:ℝ) ≤ scale*log p ∧ (scale:ℝ)*log p ≤ top p := by
  rcases p with _|i
  · omega
  exact log_code hp (of_decide_eq_true
    (List.all_eq_true.mp log_table i (List.mem_range.mpr (by omega))))

theorem log_idx' {n : ℕ} (hn : n ≤ 180) :
    ∀ i ∈ Icc 1 n, (bot i:ℝ) ≤ scale*log i ∧ (scale:ℝ)*log i ≤ top i := by
  intro i hi
  exact log_idx (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans hn)

namespace L

theorem uvalid : valid u 180 := by unfold valid; decide +kernel
theorem vvalid : valid v 180 := by unfold valid; decide +kernel
theorem slope : dot u id = den*180 + dot v id := by decide +kernel
theorem total : ∑ i ∈ Icc 1 180, weight u v i * (i:ℝ) = den*(180:ℝ) := by
  simpa only [Nat.cast_ofNat] using weight_total uvalid vvalid slope
theorem size : ∑ i ∈ Icc 1 180, |weight u v i| ≤ den*(126:ℝ)/10 := by
  simpa only [Nat.cast_ofNat] using weight_abs uvalid vvalid (B:=126) (by decide +kernel)

theorem moment : den*(180:ℝ)*(log 180 + 0.3503) ≤
    ∑ i ∈ Icc 1 180, weight u v i * i * log i := by
  have hc : 10000 * (dot v (fun i => i*top i) + den*180*top 180) +
      3503*den*180*scale ≤ 10000*dot u (fun i => i*bot i) := by decide +kernel
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hc
  have h₁ := weight_log_lower uvalid vvalid (by decide : 0 < scale) (log_idx' le_rfl)
  have h₂ := mul_le_mul_of_nonneg_left (log_idx (p:=180) (by decide) le_rfl).2
    (show 0 ≤ den*(180:ℝ) by positivity)
  push_cast at ht h₂
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale by norm_num [scale])
  linarith only [ht,h₁,h₂]

end L

namespace U

theorem uvalid : valid u 30 := by unfold valid; decide +kernel
theorem vvalid : valid v 30 := by unfold valid; decide +kernel
theorem slope : dot u id = den*30 + dot v id := by decide +kernel
theorem total : ∑ i ∈ Icc 1 30, weight u v i * (i:ℝ) = den*(30:ℝ) := by
  simpa only [Nat.cast_ofNat] using weight_total uvalid vvalid slope
theorem size : ∑ i ∈ Icc 1 30, |weight u v i| ≤ den*(65:ℝ)/10 := by
  simpa only [Nat.cast_ofNat] using weight_abs uvalid vvalid (B:=65) (by decide +kernel)

theorem moment : (∑ i ∈ Icc 1 30, weight u v i * i * log i) ≤
    den*(30:ℝ)*(log 30 + 0.5955) := by
  have hc : 10000 * dot u (fun i => i*top i) ≤
      10000 * (dot v (fun i => i*bot i) + den*30*bot 30) + 5955*den*30*scale := by decide +kernel
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hc
  have h₁ := weight_log_upper uvalid vvalid (by decide : 0 < scale) (log_idx' (by decide))
  have h₂ := mul_le_mul_of_nonneg_left (log_idx (p:=30) (by decide) (by decide)).1
    (show 0 ≤ den*(30:ℝ) by positivity)
  push_cast at ht h₂
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale by norm_num [scale])
  linarith only [ht,h₁,h₂]

end U

end Whole.Five.Dual
end

/-! Uniform error for the log-factorial approximation, including the floor. -/
noncomputable section
namespace Whole.Five.Dual
open Real Finset

def logFact (n : ℕ) := ∑ i ∈ range n, log ((i:ℝ)+1)
def mainTerm (x : ℝ) := x * log x - x

theorem convex {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*log x ≤ mainTerm y - mainTerm x ∧
    mainTerm y - mainTerm x ≤ (y-x)*log y := by
  have h₁ := log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h₁
  rw [log_div hy.ne' hx.ne'] at h₂
  have a := mul_le_mul_of_nonneg_right h₁ hy.le
  have b := mul_le_mul_of_nonneg_right h₂ hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne'] at a
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at b
  unfold mainTerm
  constructor <;> linarith only [a,b]

theorem stirling_nat {n : ℕ} (hn : 1 ≤ n) :
    mainTerm n + 1 ≤ logFact n ∧ logFact n ≤ mainTerm n + 1 + log n := by
  induction n,hn using Nat.le_induction with
  | base => simp [logFact,mainTerm]
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    obtain ⟨a,b⟩ := convex hp (show 0 < (n:ℝ)+1 by positivity)
    rw [show logFact (n+1) = logFact n + log (n+1:ℝ) by unfold logFact; rw [sum_range_succ]]
    push_cast
    constructor <;> linarith only [a,b,ih.1,ih.2]

theorem stirling_real {x y : ℝ} (hy : 1 ≤ y) (hx : y ≤ x) :
    |logFact ⌊y⌋₊ - mainTerm y| ≤ 1 + log x := by
  have hq : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy
  have hq' : 1 ≤ (⌊y⌋₊:ℝ) := by exact_mod_cast hq
  have hy' : 0 < y := by linarith
  have hle := Nat.floor_le hy'.le
  obtain ⟨a,b⟩ := convex (lt_of_lt_of_le zero_lt_one hq') hy'
  obtain ⟨c,d⟩ := stirling_nat hq
  have h₁ := mul_nonneg (sub_nonneg.mpr hle) (log_nonneg hq')
  have h₂ := mul_le_of_le_one_left (log_nonneg hy) (show y - ⌊y⌋₊ ≤ 1 by
    linarith [Nat.lt_floor_add_one y])
  have h₃ := log_le_log hy' hx
  have h₄ := log_le_log (lt_of_lt_of_le zero_lt_one hq') (hle.trans hx)
  exact abs_le.mpr ⟨by linarith only [h₂,h₃,b,c],by linarith only [h₁,h₄,a,d]⟩

theorem log20k : log 20000 ≤ 10 := by
  have h : (20000:ℝ)^10 ≤ 2^143 := by norm_num
  have h' := log_le_log (by positivity) h
  rw [log_pow,log_pow] at h'
  push_cast at h'
  linarith only [h',Real.log_two_lt_d9]

theorem log_big {x : ℝ} (hx : 20000 ≤ x) : log x ≤ 0.0005*x ∧ 1 + log x ≤ 0.00055*x := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x/20000 by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  constructor <;> linarith only [log20k,h,hx]

end Whole.Five.Dual
end

/-! Transfer log-factorial bounds through a signed combination. -/
noncomputable section
open Real Finset
namespace Whole.Five.Dual

def model (w : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Icc 1 n, w i * logFact ⌊(i:ℝ)*x/n⌋₊

def moment (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Icc 1 n, w i * i * log i

variable {w : ℕ → ℝ} {n : ℕ} {x : ℝ}

theorem weighted_model (hn : 0 < n) (hx : (n:ℝ) ≤ x)
    (ht : ∑ i ∈ Icc 1 n, w i * i = (den:ℝ)*n) :
    |model w n x - x/n*(moment w n + den*n*(log x - log n - 1))| ≤
      (∑ i ∈ Icc 1 n, |w i|)*(1+log x) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx' := hp.trans_le hx
  have he : (∑ i ∈ Icc 1 n, w i * mainTerm ((i:ℝ)*x/n)) =
      x/n*(moment w n + den*n*(log x - log n - 1)) := by
    rw [← ht,moment,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1)
    rw [mainTerm,log_div (by positivity) hp.ne',log_mul hi'.ne' hx'.ne']
    ring
  rw [← he,model,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  have hl : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have hu : (i:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hi).2
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply stirling_real
  · rw [le_div_iff₀ hp,one_mul]
    exact hx.trans (le_mul_of_one_le_left hx'.le hl)
  · rw [div_le_iff₀ hp,mul_comm x]
    exact mul_le_mul_of_nonneg_right hu hx'.le

theorem model_error (hn : 0 < n) (hx : (n:ℝ) ≤ x) (hx' : 20000 ≤ x)
    (ht : ∑ i ∈ Icc 1 n, w i * i = (den:ℝ)*n)
    {B : ℝ} (hb : ∑ i ∈ Icc 1 n, |w i| ≤ (den:ℝ)*B/10) :
    |model w n x - x/n*(moment w n + den*n*(log x - log n - 1))| ≤
      den*x*(B*0.000055) := by
  have h := weighted_model hn hx ht
  have hh := (log_big hx').2
  have hp : 0 ≤ x := by linarith
  have hb' : 0 ≤ (den:ℝ)*B/10 := le_trans (by positivity) hb
  refine h.trans ?_
  calc
    _ ≤ (den:ℝ)*B/10 * (0.00055*x) :=
      mul_le_mul hb hh (by linarith [log_nonneg (show 1 ≤ x by linarith)]) hb'
    _ = _ := by ring

end Whole.Five.Dual
end

/-! Weighted sums of log-factorials via the von Mangoldt convolution. -/
noncomputable section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace Whole.Five.Dual

def D (x : ℕ) := ∑ d ∈ Icc 1 x, Λ d / d

theorem convolution {x : ℕ} {y : ℝ} (h : y ≤ x) :
    logFact ⌊y⌋₊ = ∑ d ∈ Icc 1 x, Λ d * ⌊y/d⌋₊ := by
  have hxy : ⌊y⌋₊ ≤ x := Nat.floor_le_of_le h
  have he (i : ℕ) (hi : i ∈ range ⌊y⌋₊) :
      log ((i:ℝ)+1) = ∑ d ∈ Icc 1 x, if d ∣ i+1 then Λ d else 0 := by
    rw [← Nat.cast_add_one,← vonMangoldt_sum,← sum_filter]
    congr 1
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    have hx := (mem_range.mp hi)
    constructor
    · intro hd
      have hd' := Nat.pos_of_dvd_of_pos hd.1 (show 0 < i+1 by omega)
      have hdi := Nat.le_of_dvd (show 0 < i+1 by omega) hd.1
      exact ⟨⟨hd',by omega⟩,hd.1⟩
    · intro hd
      exact ⟨hd.2,by omega⟩
  unfold logFact
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples,Nat.floor_div_natCast,mul_comm]

theorem log_four : Real.log 4 ≤ 1.4 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

theorem psi_bound {x : ℕ} {y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) :
    ∑ d ∈ Icc 1 x, (if 1 ≤ y/(d:ℝ) then Λ d else 0) ≤ 5.4*y := by
  have hp : ⌊y⌋₊ ≤ x := Nat.floor_le_of_le hx
  have he : (Icc 1 x).filter (fun d : ℕ => 1 ≤ y/(d:ℝ)) = Ioc 0 ⌊y⌋₊ := by
    ext d
    rw [mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨hd,_⟩,h⟩
      have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
      rw [le_div_iff₀ hd',one_mul] at h
      exact ⟨hd,Nat.le_floor h⟩
    · rintro ⟨hd,h⟩
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
      exact ⟨⟨hd,h.trans hp⟩,(le_div_iff₀ hd').mpr
        (by rw [one_mul]; exact (Nat.le_floor_iff hy).mp h)⟩
  rw [← sum_filter,he]
  have h := Chebyshev.psi_le_const_mul_self hy
  change (∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d) ≤ _ at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [log_four]) hy)

end Whole.Five.Dual
end

/-! Transfer pointwise inequalities for the floor kernels to the von Mangoldt sum. -/
noncomputable section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace Whole.Five.Dual

variable {n x : ℕ} {u v : Vec}

theorem convolution_model (w : ℕ → ℝ) (hn : 0 < n) (x : ℕ) :
    model w n x = ∑ d ∈ Icc 1 x, Λ d * F w n ((x:ℝ)/n/d) := by
  unfold model F
  have he (i : ℕ) (hi : i ∈ Icc 1 n) :
      logFact ⌊(i:ℝ)*x/n⌋₊ = ∑ d ∈ Icc 1 x, Λ d * ⌊((i:ℝ)*x/n)/d⌋₊ := by
    apply convolution
    rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),mul_comm (x:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hi).2) (Nat.cast_nonneg _)
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := Icc 1 x)]
  refine sum_congr rfl fun i hi => ?_
  rw [he i hi,Finset.mul_sum]
  apply sum_congr rfl
  intro d _
  rw [← mul_div_assoc,← mul_div_assoc]
  ring

theorem model_lower (hn : 0 < n) (hu : valid u n) (hv : valid v n)
    (hl : lower u v n) (ht : dot u _root_.id = den*n+dot v _root_.id) (x : ℕ) :
    model (weight u v) n x ≤ den*(x:ℝ)*D x := by
  rw [convolution_model _ hn,D,Finset.mul_sum]
  apply sum_le_sum
  intro d _
  have h := low_all hn hu hv hl ht (show 0 ≤ (x:ℝ)/n/d by positivity)
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine (mul_le_mul_of_nonneg_left h vonMangoldt_nonneg).trans_eq ?_
  field_simp

theorem model_upper (hn : 0 < n) (hu : valid u n) (hv : valid v n)
    (hl : upper u v n) (ht : dot u _root_.id = den*n+dot v _root_.id) (x : ℕ) :
    den*(x:ℝ)*D x ≤ model (weight u v) n x + den*(5.4*(x:ℝ)/n) := by
  rw [convolution_model _ hn,D,Finset.mul_sum]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have he := psi_bound (show 0 ≤ (x:ℝ)/n by positivity)
    (div_le_self (Nat.cast_nonneg x) hp')
  rw [← mul_div_assoc] at he
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he den_pos.le))
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  have hh : 1 ≤ (n:ℝ)*((x:ℝ)/n/d) := by
    rw [← mul_div_assoc,mul_div_cancel₀ _ hp.ne',le_div_iff₀ hd',one_mul]
    exact_mod_cast (mem_Icc.mp hd).2
  have h := high_all hn hu hv hl ht (by positivity) hh
  have h' := mul_le_mul_of_nonneg_left h (vonMangoldt_nonneg (n:=d))
  rw [mul_add] at h'
  convert h' using 1
  · field_simp
  · split <;> ring

end Whole.Five.Dual
end

/-! Explicit elementary estimate on the sum of Λ(d)/d. -/
noncomputable section
open Real Finset
namespace Whole.Five.Dual

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
theorem D_bounds {x : ℕ} (hx : 20000 ≤ x) :
    log x - 0.65663 ≤ D x ∧ D x ≤ log x - 0.2209 := by
  have hx' : (20000:ℝ) ≤ x := by exact_mod_cast hx
  have hp : 0 < (x:ℝ) := by linarith
  have hp' := mul_pos den_pos hp
  constructor
  · have h₁ := model_lower (by decide) L.uvalid L.vvalid L.verified L.slope x
    have h₂ := (abs_le.mp (model_error (n:=180) (by decide) (by push_cast; linarith)
      hx' (by push_cast; exact L.total) L.size)).1
    have h₃ := mul_le_mul_of_nonneg_left L.moment hp.le
    unfold moment at h₂
    push_cast at h₂
    apply le_of_mul_le_mul_left _ hp'
    linarith only [h₁,h₂,h₃]
  · have h₁ := model_upper (by decide) U.uvalid U.vvalid U.verified U.slope x
    have h₂ := (abs_le.mp (model_error (n:=30) (by decide) (by push_cast; linarith)
      hx' (by push_cast; exact U.total) U.size)).2
    have h₃ := mul_le_mul_of_nonneg_left U.moment hp.le
    unfold moment at h₂
    push_cast at h₁ h₂
    apply le_of_mul_le_mul_left _ hp'
    linarith only [h₁,h₂,h₃,hp']

end Whole.Five.Dual
end
