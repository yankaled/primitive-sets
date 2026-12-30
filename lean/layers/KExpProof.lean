import KERound

/-! A single rounded Horner pass gives the scaled exponential. Each
stage contracts its inherited error by at least a factor of two. -/
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Real
namespace Whole.Grid.K.CE

lemma horner_zero (u : ℕ) : eHorner u 0 = S := rfl
lemma horner_succ (u i : ℕ) : eHorner u (i+1) =
    eStep u (55-i) (eHorner u i) := rfl
lemma square_zero (a : ℕ) : eSquare a 0 = a := rfl
lemma square_succ (a n : ℕ) : eSquare a (n+1) =
    eSquare a n * eSquare a n / S := rfl

variable {u f k : ℕ} {w H : ℝ}

lemma step_error (hk : 1 ≤ k) (hw : w = (u:ℝ)/S) (hu : w ≤ 1/2)
    (hf : f ≤ S) (he : |(f:ℝ) - S*H| ≤ 2) :
    |(eStep u k f:ℝ) - S*(1-w*H/k)| ≤ 2 := by
  have hs := Spos
  have hw' : 0 ≤ w := by rw [hw]; positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hf' : (f:ℝ) ≤ S := by exact_mod_cast hf
  obtain ⟨hl,hr⟩ := rounded (u*f) (S*k) (Nat.mul_pos S_pos hk)
  rw [Nat.cast_mul,Nat.cast_mul,show (u:ℝ)*f/(S*k) = w*f/k by rw [hw]; ring] at hl hr
  have hb : w * f / k ≤ (S:ℝ) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < k)]
    exact (mul_le_mul (by linarith : w ≤ 1) hf' (by positivity) zero_le_one).trans
      (by simpa using mul_le_mul_of_nonneg_left hk' hs.le)
  have hm : u*f/(S*k) ≤ S := by exact_mod_cast hl.trans hb
  have hd : |w * f / k - S * (w * H / k)| ≤ 1 := by
    rw [← mul_div_assoc,← sub_div,show w*f - S*(w*H) = w*((f:ℝ)-S*H) by ring,
      abs_div,abs_mul,abs_of_nonneg hw',abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),
      div_le_one (by linarith : (0:ℝ)<k)]
    exact (mul_le_mul hu he (abs_nonneg _) (by norm_num)).trans (by linarith)
  change |(↑(S-u*f/(S*k)):ℝ) - S*(1-w*H/k)| ≤ 2
  rw [Nat.cast_sub hm]
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma horner_error (hw : w = (u:ℝ)/S) (hu : w ≤ 1/2) (n : ℕ) (hn : n ≤ 55) :
    eHorner u n ≤ S ∧ |(eHorner u n:ℝ)-S*Fixed.H w (55-n) n| ≤ 2 := by
  induction n with
  | zero => simp [horner_zero,Fixed.H]
  | succ n ih =>
    obtain ⟨hf,he⟩ := ih (by omega)
    have hk : 55-(n+1)+1 = 55-n := by omega
    rw [horner_succ,Fixed.H,hk]
    exact ⟨Nat.sub_le _ _,step_error (by omega) hw hu hf he⟩

lemma initial_error (hw : w = (u:ℝ)/S) (hu : w ≤ 1/2^16) :
    eHorner u 55 ≤ S ∧ |(eHorner u 55:ℝ)-S*exp (-w)| ≤ 4 := by
  have hs := Spos
  have hp : 0 ≤ w := by rw [hw]; positivity
  obtain ⟨hb,he⟩ := horner_error hw (by linarith) 55 le_rfl
  have ht := Fixed.H_error hp hu
  rw [scale_eq,le_div_iff₀ hs] at ht
  have hv : |(S:ℝ) * (exp (-w) - Fixed.H w 0 55)| ≤ 2 := by
    rw [abs_mul,abs_of_pos hs,mul_comm]
    exact ht
  rw [Nat.sub_self] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  exact ⟨hb,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma square_error {e : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1)
    (hf : f ≤ S) (he : |(f:ℝ) - S*w| ≤ e) :
    f*f/S ≤ S ∧ |(↑(f*f/S):ℝ) - S*(w*w)| ≤ 2*e+1 := by
  have hs := Spos
  have hf' : (f:ℝ) ≤ S := by exact_mod_cast hf
  obtain ⟨hl,hr⟩ := rounded (f*f) S S_pos
  rw [Nat.cast_mul] at hl hr
  have hb : (f:ℝ)*f/S ≤ S := (div_le_iff₀ hs).mpr (by gcongr)
  have hm : f*f/S ≤ S := by exact_mod_cast hl.trans hb
  have hd : |(f:ℝ)*f/S - S*(w*w)| ≤ 2*e := by
    rw [show (f:ℝ)*f/S - S*(w*w) = (f-S*w)*(f+S*w)/S by field_simp; ring,
      abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (f:ℝ)+S*w by positivity),
      abs_of_pos hs,div_le_iff₀ hs]
    have ht : (f:ℝ)+S*w ≤ 2*S := by linarith [mul_le_of_le_one_right hs.le hu]
    exact (mul_le_mul he ht (by positivity) ((abs_nonneg _).trans he)).trans_eq (by ring)
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  exact ⟨hm,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma squares_error (hw : w = (u:ℝ)/S) (hu : w ≤ 1/2^16) (n : ℕ) :
    eSquare (eHorner u 55) n ≤ S ∧
    |(eSquare (eHorner u 55) n:ℝ)-S*exp (-(w * (2:ℝ)^n))| ≤ 5*2^n-1 := by
  induction n with
  | zero => simpa [square_zero,show (5:ℝ)-1=4 by norm_num] using initial_error hw hu
  | succ n ih =>
    have hs := Spos
    have hp : 0 ≤ w := by rw [hw]; positivity
    have he := square_error (exp_pos _).le (exp_le_one_iff.mpr
      (neg_nonpos.mpr (show 0 ≤ w*2^n by positivity))) ih.1 ih.2
    rw [square_succ,pow_succ,← mul_assoc,mul_two,neg_add,exp_add]
    exact ⟨he.1,he.2.trans_eq (by ring)⟩

end Whole.Grid.K.CE
end

/-! Expanding the argument after the initial floor loses at most 2^28
units. The exponential is 1-Lipschitz on the negative half-line. -/
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Real
namespace Whole.Grid.K

namespace CE
lemma exp_lip {x y : ℝ} (hy : 0 ≤ y) (hl : y ≤ x) :
    exp (-x) ≤ exp (-y) ∧ exp (-y)-exp (-x) ≤ x-y := by
  refine ⟨exp_le_exp.mpr (neg_le_neg hl),?_⟩
  have h : exp (-y)*(y-x+1) ≤ exp (-x) := by
    exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos _).le).trans_eq
      (by rw [← exp_add]; congr 1; ring)
  have hm := mul_le_of_le_one_left (sub_nonneg.mpr hl) (exp_le_one_iff.mpr (neg_nonpos.mpr hy))
  linarith

lemma eError_eq : (eError:ℝ) = 6*2^28 := by
  change (↑(6*2^28:ℕ):ℝ) = _
  norm_num

lemma argument {a : I} {x : ℝ} (ha : a.Ok x) (hl : a.lo < 896*S) :
    let u : ℕ := a.lo/2^28
    let w := (u:ℝ)/S
    w ≤ 1/2^16 ∧ w*2^28 ≤ x ∧ (S:ℝ)*(x-w*2^28) ≤ a.hi-a.lo+2^28 := by
  let u : ℕ := a.lo/2^28
  let w := (u:ℝ)/S
  have hs := Spos
  have hh : (a.lo:ℝ) < 896*S := by exact_mod_cast hl
  obtain ⟨h₁,h₂⟩ := rounded a.lo (2^28) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀ (by positivity)] at h₁
  rw [Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)] at h₂
  have eq : (S:ℝ)*w = u := mul_div_cancel₀ _ hs.ne'
  change (u:ℝ)*2^28 ≤ _ at h₁
  change (a.lo:ℝ) ≤ ((u:ℝ)+1)*2^28 at h₂
  change w ≤ _ ∧ w*_ ≤ _ ∧ _ * (x-w*_) ≤ _
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hs
    linarith only [eq,h₁,hh,hs]
  · apply le_of_mul_le_mul_left _ hs
    rw [← mul_assoc,eq]
    exact h₁.trans ha.1
  rw [mul_sub,← mul_assoc,eq]
  linarith only [ha.2,h₂]

lemma neg_regular {a : I} {x : ℝ} (ha : a.Ok x) (hl : a.lo < 896*S) :
    let f := eSquare (eHorner (a.lo/2^28) 55) 28
    (I.mk (f-eError-(a.hi-a.lo)) (f+eError)).Ok (exp (-x)) := by
  let u : ℕ := a.lo/2^28
  let w := (u:ℝ)/S
  let f := eSquare (eHorner u 55) 28
  have hs := Spos
  obtain ⟨hw,hx,hd⟩ := argument ha hl
  have he := (squares_error (u:=u) (w:=w) rfl hw 28).2
  have hh : a.lo ≤ a.hi := by exact_mod_cast ha.1.trans ha.2
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hm : 0 ≤ w*2^28 := by unfold w; positivity
  obtain ⟨hl₁,hl₂⟩ := exp_lip hm hx
  have hp := mul_le_mul_of_nonneg_left hl₁ hs.le
  have hq := mul_le_mul_of_nonneg_left hl₂ hs.le
  change (S:ℝ)*(x-w*2^28) ≤ a.hi-a.lo+2^28 at hd
  change _ ≤ (f:ℝ) - S*exp (-(w*2^28)) at h₁
  change (f:ℝ) - S*exp (-(w*2^28)) ≤ _ at h₂
  change (I.mk (f-eError-(a.hi-a.lo)) (f+eError)).Ok (exp (-x))
  simp only [I.Ok,Nat.sub_sub,Nat.cast_add,eError_eq]
  constructor
  · apply clip_le (mul_nonneg hs.le (exp_pos _).le)
    rw [Nat.cast_add,Nat.cast_sub hh,eError_eq]
    linarith only [h₂,hd,hq]
  linarith only [h₁,hp]

end CE

theorem negExp_ok {a : I} {x : ℝ} (ha : a.Ok x) : (negExp a).Ok (exp (-x)) := by
  rw [negExp]
  cases h : Nat.ble (Nat.mul 896 S) a.lo with
  | false =>
    apply CE.neg_regular ha
    exact Nat.lt_of_not_ge (fun he => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr he)))
  | true =>
    have h' : 896*S ≤ a.lo := Nat.ble_eq.mp h
    have hh : 896*(S:ℝ) ≤ a.lo := by exact_mod_cast h'
    have hx : 896 ≤ x := le_of_mul_le_mul_right (hh.trans (by rw [mul_comm x]; exact ha.1)) Spos
    have he := Fixed.exp_small hx
    rw [CE.scale_eq] at he
    change (I.mk 0 1).Ok (exp (-x))
    simp only [I.Ok,Nat.cast_zero,Nat.cast_one]
    exact ⟨mul_nonneg Spos.le (exp_pos _).le,he⟩

end Whole.Grid.K
end

/-! Truncated positive series for log ((1+z)/(1-z)). The power is stored
as one downward rounded integer. Its error is bounded by four units. -/
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Real
namespace Whole.Grid.K.CE

lemma series_zero (v k p : ℕ) : lSeries v 0 k p = 0 := rfl
lemma series_early (v n k p : ℕ) (h : p ≤ 2^384) : lSeries v (n+1) k p = 0 := by
  change (bif Nat.ble p (2^384) then 0 else 2*p/(2*k+1)+lSeries v n (k+1) (p*v/S)) = _
  rw [Nat.ble_eq.mpr h]
  rfl
lemma series_step (v n k p : ℕ) (h : ¬p ≤ 2^384) :
    lSeries v (n+1) k p = 2*p/(2*k+1)+lSeries v n (k+1) (p*v/S) := by
  have e : Nat.ble p (2^384) = false := Bool.eq_false_iff.mpr (fun hh => h (Nat.ble_eq.mp hh))
  change (bif Nat.ble p (2^384) then 0 else 2*p/(2*k+1)+lSeries v n (k+1) (p*v/S)) = _
  rw [e]
  rfl

variable {v p q : ℕ} {z x : ℝ}

lemma sq_under (hp : Under p z 1) (hl : z ≤ 1/2) : Under (p*p/S) (z*z) 2 := by
  have h := hp.mul hp (by norm_num)
  exact ⟨h.low,h.high.trans (by linarith)⟩

lemma power_step (hz : 0 ≤ z) (hl : z ≤ 1/2) (hv : Under v (z*z) 2)
    (k : ℕ) (hp : Under p (z^(2*k+1)) 4) :
    Under (p*v/S) (z^(2*(k+1)+1)) 4 := by
  have hx : z^(2*k+1) ≤ z := by
    simpa [pow_one] using pow_le_pow_of_le_one hz (by linarith : z ≤ 1)
      (show 1 ≤ 2*k+1 by omega)
  have h := hp.mul hv (by norm_num)
  rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add,sq]
  exact ⟨h.low,h.high.trans (by nlinarith)⟩

lemma divide_term (hp : Under p x 4) (hq : 0 < q) :
    Under (2*p/q) (2*x/q) 9 := by
  obtain ⟨hl,hu⟩ := rounded (2*p) q hq
  rw [Nat.cast_mul,Nat.cast_ofNat] at hl hu
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨hl.trans ?_,?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hp.low]) (by positivity)
  have hq₀ : 0 < (q:ℝ) := by linarith
  rw [← mul_div_assoc,div_le_iff₀ hq₀]
  rw [div_le_iff₀ hq₀] at hu
  linarith only [hp.high,hu,hq']

lemma early_bound (hz : 0 ≤ z) (hl : z ≤ 1/2) (k : ℕ) (hk : z^(2*k+1)*(S:ℝ) ≤ 2^386) :
    Under 0 (Fixed.logRest z k) (2^388) := by
  obtain ⟨h₁,h₂⟩ := Fixed.logRest_bound hz hl k
  exact ⟨by simpa using mul_nonneg Spos.le h₁, by
    rw [Nat.cast_zero,zero_add]
    linarith only [hk,mul_le_mul_of_nonneg_left h₂ Spos.le]⟩

lemma series_under (hz : 0 ≤ z) (hl : z ≤ 1/2) (hv : Under v (z*z) 2)
    (n k : ℕ) (hk : n+k=256) (hp : Under p (z^(2*k+1)) 4) :
    Under (lSeries v n k p) (Fixed.logRest z k) (2^388 + 9*n) := by
  induction n generalizing k p with
  | zero =>
    have he : k = 256 := by omega
    subst k
    rw [series_zero,Nat.cast_zero,mul_zero,add_zero]
    apply early_bound hz hl
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hl _) Spos.le).trans
      (by rw [scale_pow]; norm_num)
  | succ n ih =>
    by_cases h : p ≤ 2^384
    · have hf : (p:ℝ) ≤ 2^384 := by exact_mod_cast h
      have hs := early_bound hz hl k (by linarith only [hf,hp.high])
      rw [series_early _ _ _ _ h]
      exact ⟨hs.low,hs.high.trans (by have := Nat.cast_nonneg (α:=ℝ) (n+1); linarith)⟩
    have hm := ih (k+1) (by omega) (power_step hz hl hv k hp)
    have hd := divide_term hp (show 0 < 2*k+1 by omega)
    rw [series_step _ _ _ _ h,Fixed.logRest_succ hz hl]
    constructor
    · rw [Nat.cast_add,mul_add]
      exact add_le_add hd.low hm.low
    rw [Nat.cast_add (2*p/(2*k+1)),Nat.cast_succ n,mul_add]
    linarith only [hm.high,hd.high]

end Whole.Grid.K.CE
end

/-! Reduction of a positive argument to a single integer between S
and 2S. The normalized ratio yields z in [0,1/3]. -/
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Real
namespace Whole.Grid.K.CE

lemma unit_log {p : ℕ} (hp : S ≤ p) (hq : p ≤ 2*S) :
    Under (lUnit p) (log ((p:ℝ)/S)) lError := by
  let z := ((p:ℝ)-S)/(p+S:ℝ)
  let r := S*(p-S)/(p+S)
  have hs := Spos
  have hp' : (S:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (p:ℝ) ≤ 2*S := by exact_mod_cast hq
  have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have hl : z ≤ 1/2 := (div_le_iff₀ (by positivity : (0:ℝ) < p+S)).mpr (by linarith)
  have hr : Under r z 1 := by
    obtain ⟨h₁,h₂⟩ := rounded (S*(p-S)) (p+S) (Nat.add_pos_right _ S_pos)
    rw [Nat.cast_mul,Nat.cast_sub hp,Nat.cast_add,mul_div_assoc] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have he : Fixed.logRest z 0 = log ((p:ℝ)/S) := by
    have hi : (1+z)/(1-z) = (p:ℝ)/S := by
      rw [div_eq_iff (by linarith : 1-z ≠ 0)]
      unfold z
      field_simp
      ring
    unfold Fixed.logRest
    simp only [Nat.add_zero]
    rw [(Fixed.logSum hz hl).tsum_eq,← log_div
      (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0),hi]
  have hru : Under r (z^(2*0+1)) 4 := by
    rw [show 2*0+1=1 by decide,pow_one]
    exact ⟨hr.low,hr.high.trans (by linarith)⟩
  have hm := series_under hz hl (sq_under hr hl) 256 0 rfl hru
  rw [← he]
  have hle : (2:ℝ)^388+9*(256:ℕ) ≤ lError := by
    change _ ≤ (↑((2:ℕ)^396):ℝ)
    norm_num
  exact ⟨hm.low,hm.high.trans (add_le_add le_rfl hle)⟩

lemma two_log : Under lTwo (log 2) lError := by
  have h := unit_log (show S ≤ 2*S by omega) le_rfl
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ Spos.ne'] at h
  exact h

lemma log2_bounds {p : ℕ} (hp : S ≤ p) :
    let k := Nat.log2 (p/S)
    S ≤ p/2^k ∧ p/2^k ≤ 2*S := by
  let k := Nat.log2 (p/S)
  have hs := S_pos
  have h : 1 ≤ p/S := (Nat.le_div_iff_mul_le hs).mpr (by simpa using hp)
  have hl := (Nat.le_log2 (show p/S ≠ 0 by omega)).mp (show k ≤ Nat.log2 (p/S) from le_rfl)
  have hu : p/S < 2^(k+1) := by
    by_contra! he
    have h' : k+1 ≤ k := (Nat.le_log2 (show p/S ≠ 0 by omega)).mpr he
    omega
  have h₀ : 0 < (2:ℕ)^k := by positivity
  have h₁ : 2^k*S ≤ p := (Nat.le_div_iff_mul_le hs).mp hl
  have h₂ : p < 2^(k+1)*S := by
    by_contra! he
    exact hu.not_ge ((Nat.le_div_iff_mul_le hs).mpr he)
  refine ⟨(Nat.le_div_iff_mul_le h₀).mpr (by rwa [Nat.mul_comm]),?_⟩
  exact (Nat.div_lt_iff_lt_mul h₀).mpr
    (by rwa [show 2*S*2^k=2^(k+1)*S by ring]) |>.le

end Whole.Grid.K.CE
end

/-! One extra unit pays for normalizing the lower argument. Its distance
to the upper argument is enclosed by log(1+t) ≤ t. -/
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Real
namespace Whole.Grid.K

namespace CE

lemma scaled_log {p k : ℕ} (hp : S ≤ p/2^k) (hq : p/2^k ≤ 2*S) :
    Under (k*lTwo + lUnit (p/2^k)) (log ((p:ℝ)/S)) ((k+1:ℝ)*lError+1) := by
  have hs := Spos
  let r := p/2^k
  let a := (p:ℝ)/(2:ℝ)^k
  let b := (r:ℝ)/S
  have hp' : (S:ℝ) ≤ r := by exact_mod_cast hp
  have hr : (0:ℝ) < r := hs.trans_le hp'
  have hb : 0 < b := div_pos hr hs
  have ht : 0 < (2:ℝ)^k := by positivity
  have hdiff : (r:ℝ) ≤ a ∧ a ≤ r+1 := by
    have h := rounded p (2^k) (by positivity)
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  have ha : 0 < a := hr.trans_le hdiff.1
  have hg : 0 ≤ log (a/r) := log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hdiff.1))
  have hh : (S:ℝ)*log (a/r) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hr)) hs.le).trans
    rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hdiff.2 hs.le,hp']
  have he : log ((p:ℝ)/S) = k*log 2 + log b + log (a/r) := by
    have e : (p:ℝ)/S = 2^k * b * (a/r) := by unfold a b; field_simp
    rw [e,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hb.ne',log_pow]
  have hl := unit_log hp hq
  have htl := mul_le_mul_of_nonneg_left two_log.low (Nat.cast_nonneg (α:=ℝ) k)
  have hth := mul_le_mul_of_nonneg_left two_log.high (Nat.cast_nonneg (α:=ℝ) k)
  change Under (k*lTwo + lUnit r) _ _
  rw [he]
  change Under (lUnit r) (log b) _ at hl
  constructor
  · rw [Nat.cast_add,Nat.cast_mul]
    linarith only [htl,hl.low,mul_nonneg hs.le hg]
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [hth,hl.high,hh]

lemma log_high {a : I} {x : ℝ} (ha : a.Ok x) (hp : S ≤ a.lo) :
    let k := (a.lo/S).log2
    let b := S + k*lTwo + lUnit (a.lo/2^k)
    let e := (k+1)*lError + 1
    (I.mk b (b + e + up (S*(a.hi-a.lo)) a.lo)).LogOK (log x) := by
  let k := (a.lo/S).log2
  have hs := Spos
  have hp₀ := S_pos.trans_le hp
  have hp' : (0:ℝ) < a.lo := by exact_mod_cast hp₀
  have hx := ha.pos hp₀
  have hd : a.lo ≤ a.hi := by exact_mod_cast ha.1.trans ha.2
  have hh := log2_bounds hp
  have hu := scaled_log (k:=k) hh.1 hh.2
  have hl := Real.log_le_log (div_pos hp' hs)
    ((div_le_iff₀ hs).mpr (by rw [mul_comm]; exact ha.1))
  have hg : (S:ℝ)*(log x-log (a.lo/S)) ≤ up (S*(a.hi-a.lo)) a.lo := by
    rw [← log_div hx.ne' (div_pos hp' hs).ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos hx (div_pos hp' hs))) hs.le).trans (le_trans ?_ (ceil_div _ _ hp₀))
    rw [Nat.cast_mul,Nat.cast_sub hd,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hs.le
    rw [div_div_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne']
    linarith only [ha.2]
  change (I.mk (S + k*lTwo + lUnit (a.lo/2^k))
    (S + k*lTwo + lUnit (a.lo/2^k) + ((k+1)*lError+1)+up (S*(a.hi-a.lo)) a.lo)).Ok (log x+1)
  simp only [I.Ok,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  have h₁ := hu.low
  have h₂ := hu.high
  rw [Nat.cast_add,Nat.cast_mul] at h₁ h₂
  exact ⟨by linarith only [h₁,mul_le_mul_of_nonneg_left hl hs.le],
    by linarith only [h₂,hg]⟩

end CE

theorem logOne_ok {a : I} {x : ℝ} (ha : a.Ok x) (h : S ≤ 2*a.lo) :
    (logOne a).LogOK (log x) := by
  rw [logOne]
  cases h' : Nat.ble S a.lo with
  | true => exact CE.log_high ha (Nat.ble_eq.mp h')
  | false =>
    have hs := Spos
    have hp : 0 < a.lo := by have := S_pos; omega
    have hx := ha.pos hp
    have hm : (S:ℝ) ≤ 2*a.lo := by exact_mod_cast h
    have hu := Real.one_sub_inv_le_log_of_pos hx
    have hl := Real.log_le_sub_one_of_pos hx
    have hh : 0 ≤ log x + 1 := by
      have hn : x⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hx).mpr
        (le_of_mul_le_mul_left (by linarith only [hm,ha.1]) hs)
      linarith
    have hq : (S:ℝ)*x⁻¹ ≤ up (S*S) a.lo := by
      apply le_trans _ (CE.ceil_div _ _ hp)
      rw [Nat.cast_mul,← div_eq_mul_inv]
      exact (div_le_div_iff₀ hx (by exact_mod_cast hp)).mpr
        (by linarith only [mul_le_mul_of_nonneg_left ha.1 hs.le])
    change (I.mk (2*S-up (S*S) a.lo) a.hi).Ok (log x+1)
    constructor
    · apply CE.clip_le (mul_nonneg hs.le hh)
      rw [Nat.cast_mul,Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_left hu hs.le,hq]
    exact (mul_le_mul_of_nonneg_left (by linarith : log x+1 ≤ x) hs.le).trans ha.2

end Whole.Grid.K
end
