module
public import Products.KBins

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

def mult (p : ℕ) : ℝ := if p = 2 then 4/5 else 5/4
def price (p : ℕ) : ℝ := mult p / p
def debt (k h : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (h:ℝ) / k * (x / n) ^ (h : ℝ)⁻¹

lemma mult_pos (p : ℕ) : 0 < mult p := by unfold mult; split <;> norm_num

lemma price_pos {p : ℕ} (hp : 0 < p) : 0 < price p := div_pos (mult_pos _) (by positivity)

lemma mix {p a b r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    p ^ (r * a + (1-r)*b) ≤ r * p^a + (1-r)*p^b := by
  rw [Real.rpow_add hp, mul_comm r a, mul_comm (1-r) b, Real.rpow_mul hp.le, Real.rpow_mul hp.le]
  exact Real.geom_mean_le_arith_mean2_weighted hr (by linarith) (by positivity)
    (by positivity) (by ring)

lemma beta_lb {k : ℕ} (hk : 3 ≤ k) : (2/3 : ℝ) ≤ beta k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have ht := inv_anti₀ (by norm_num : (0:ℝ) < 3) h
  unfold beta; linarith

lemma budget {p k s : ℕ} (hp : 1 < p) (hk : 3 ≤ k) (hs : s < k) :
    wt k (p^(s+1)) + (s:ℝ) * (price p / k) ≤ wt k p := by
  have hpp : 1 < (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hk1 : 0 < (k:ℝ)-1 := by linarith
  have hb := beta_lb hk
  have hb0 : 0 < beta k := by linarith
  have hm : 1 + mult p / 2 ≤ (p:ℝ) ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hs' := Real.sq_sqrt hp0.le
    have hsn := Real.sqrt_nonneg (p:ℝ)
    unfold mult
    split
    · rename_i he
      have he' : (p:ℝ) = 2 := by exact_mod_cast he
      nlinarith
    · rename_i he
      have he' : 3 ≤ (p:ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      nlinarith
  have hm' : 1 + beta k * mult p ≤ (p:ℝ) ^ beta k := by
    have hr : 1/(2*beta k) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have ha := mix (a:=beta k) (b:=0) hp0 (by positivity) hr
    rw [show 1/(2*beta k)*beta k+(1-1/(2*beta k))*0 = 1/2 by field_simp; ring,
      Real.rpow_zero] at ha
    have hh := hm.trans ha
    field_simp at hh
    linarith
  have htop : (p:ℝ)^(-1:ℝ) + ((k:ℝ)-1)*(price p/k) ≤ wt k p := by
    rw [Real.rpow_neg hp0.le,Real.rpow_one]
    have eq : wt k p = (p:ℝ)^beta k / p := by
      rw [beta,Real.rpow_sub hp0,Real.rpow_one,wt,Real.rpow_neg hp0.le]
      field_simp
    rw [eq,price]
    unfold beta at hm' ⊢
    field_simp at hm' ⊢
    linarith
  let r : ℝ := (s:ℝ) / ((k:ℝ)-1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    have hsk : (s:ℝ)+1 ≤ k := by exact_mod_cast hs
    exact (div_le_iff₀ hk1).mpr (by linarith)
  have ha := mix (a:=-1) (b:=-(k:ℝ)⁻¹) hp0 hr hr'
  have eq : r * (-1) + (1-r) * (-(k:ℝ)⁻¹) = ((s:ℝ)+1) * (-(k:ℝ)⁻¹) := by
    unfold r; field_simp; ring
  have he : r * ((k:ℝ)-1) = s := div_mul_cancel₀ _ hk1.ne'
  rw [eq] at ha
  rw [wt, Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le, Nat.cast_add, Nat.cast_one]
  change _ ≤ r * (p:ℝ)^(-1:ℝ) + (1-r) * wt k p at ha
  linarith [mul_le_mul_of_nonneg_left htop hr, congrArg (fun u : ℝ => u * (price p/k)) he]

lemma debt_le {k h n : ℕ} {x : ℝ} (hn : 1 < n) (hh : 0 < h) (hk : h ≤ k)
    (hx : 0 < x) (hb : x ≤ 5/4) (he : h = k → x ≤ 1) :
    debt k h x n ≤ wt h n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hh' : 0 < (h:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hh.trans_le hk
  have hpow : x ≤ ((k:ℝ)/h)^h := by
    by_cases ht : h = k
    · rw [ht, div_self hk'.ne',one_pow]; exact he ht
    have hlt : (h:ℝ)+1 ≤ k := by exact_mod_cast (by omega : h+1 ≤ k)
    have h1 : 2 ≤ (1 + (h:ℝ)⁻¹)^h := by
      have ha := one_add_mul_le_pow (a:=(h:ℝ)⁻¹) (by have := inv_pos.mpr hh'; linarith) h
      rwa [mul_inv_cancel₀ hh'.ne',one_add_one_eq_two] at ha
    have h2 : 1 + (h:ℝ)⁻¹ ≤ (k:ℝ)/h := by field_simp; linarith
    exact (show x ≤ 2 by linarith).trans
      (h1.trans (pow_le_pow_left₀ (by positivity) h2 h))
  have hu := Real.rpow_le_rpow hx.le hpow (inv_nonneg.mpr hh'.le)
  rw [pow_root (by positivity) hh.ne'] at hu
  rw [debt,wt,Real.rpow_neg hn'.le,Real.div_rpow hx.le hn'.le]
  field_simp
  field_simp at hu
  exact hu

lemma debt_step {k h p n m : ℕ} {x : ℝ}
    (hk : 0 < k) (hp : 1 < p) (hn : 1 < n) (hm : 1 < m) (hpm : p*m ≤ n)
    (hh : 0 < h) (hx : 0 < x) (he : h = 1 → x ≤ mult p) :
    debt k h x n ≤ price p / k + debt k (h-1) (x / mult p) m := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have hh' : 0 < (h:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have hc := mult_pos p
  have hd := price_pos (show 0 < p by omega)
  by_cases h1 : h = 1
  · have hpn : (p:ℝ) ≤ n := by exact_mod_cast (by nlinarith : p ≤ n)
    have hb := mul_le_mul (he h1) hpn hp'.le hc.le
    subst h
    simp [debt,price]
    field_simp
    nlinarith
  let j := h-1
  have hj : 0 < j := by unfold j; omega
  have hj' : 0 < (j:ℝ) := by positivity
  let y := x / mult p / (m:ℝ)
  have hy : 0 < y := by unfold y; positivity
  have ha : x / n ≤ price p * y := by
    have hpm' : (p:ℝ)*m ≤ n := by exact_mod_cast hpm
    unfold price y
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hpm' hx.le]
  have hjh : (j:ℝ) + 1 = h := by exact_mod_cast (by unfold j; omega : j+1=h)
  have hw : (h:ℝ)⁻¹ + (j:ℝ) / h = 1 := by field_simp; linarith
  have hg := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    hd.le (show 0 ≤ y ^ (j:ℝ)⁻¹ by positivity) hw
  rw [← Real.rpow_mul hy.le, show (j:ℝ)⁻¹ * ((j:ℝ)/h) = (h:ℝ)⁻¹ by field_simp,
      ← Real.mul_rpow hd.le hy.le] at hg
  have hhx := (Real.rpow_le_rpow (by positivity) ha (inv_nonneg.mpr hh'.le)).trans hg
  change (h:ℝ) / k * (x / n) ^ (h:ℝ)⁻¹ ≤ price p / k + (j:ℝ) / k * y ^ (j:ℝ)⁻¹
  refine (mul_le_mul_of_nonneg_left hhx (show 0 ≤ (h:ℝ) / k by positivity)).trans ?_
  exact le_of_eq (by field_simp)
