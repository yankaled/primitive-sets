import Layers

/-! ## FiveTable -/
section PartFiveTable
/-! Exact fixed-point certificate for the prime data in Lemma 5.
At primes 11 through 317 the entry k is the integer part of 16384 log₂ p.
The kernel checks the table by integer powers, including its support. -/
namespace Whole.Five

def bits : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56679, 0, 60628, 0, 0,
   0, 66968, 0, 69598, 0, 0, 0, 74114, 0, 0, 0, 0, 0, 79593, 0, 81169,
   0, 0, 0, 0, 0, 85351, 0, 0, 0, 87778, 0, 88903, 0, 0, 0, 91006,
   0, 0, 0, 0, 0, 93846, 0, 0, 0, 0, 0, 96381, 0, 97169, 0, 0,
   0, 0, 0, 99386, 0, 0, 0, 100757, 0, 101414, 0, 0, 0, 0, 0, 103281,
   0, 0, 0, 104448, 0, 0, 0, 0, 0, 106098, 0, 0, 0, 0, 0, 0,
   0, 108132, 0, 0, 0, 109088, 0, 109551, 0, 0, 0, 110452, 0, 110889, 0, 0,
   0, 111741, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 114502,
   0, 0, 0, 115235, 0, 0, 0, 0, 0, 116294, 0, 116636, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 118278, 0, 118594, 0, 0, 0, 0, 0, 119515, 0, 0,
   0, 0, 0, 120401, 0, 0, 0, 120974, 0, 0, 0, 0, 0, 121808, 0, 0,
   0, 0, 0, 122614, 0, 122877, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124148,
   0, 124394, 0, 0, 0, 124879, 0, 125118, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 126502, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127809,
   0, 0, 0, 128230, 0, 128437, 0, 0, 0, 128846, 0, 0, 0, 0, 0, 129447,
   0, 129644, 0, 0, 0, 0, 0, 0, 0, 0, 0, 130605, 0, 0, 0, 0,
   0, 131164, 0, 0, 0, 0, 0, 131709, 0, 0, 0, 0, 0, 132242, 0, 132417,
   0, 0, 0, 0, 0, 132935, 0, 0, 0, 133274, 0, 133442, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 134262, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 135366, 0, 0, 0, 135672, 0, 135823, 0, 0, 0, 136123]

def k (p : ℕ) : ℕ := bits.getD p 0
def scale : ℕ := 16384*1000000
def lo (p : ℕ) : ℕ := k p * 693147
def hi (p : ℕ) : ℕ := (k p + 1) * 693148
def a (p : ℕ) : ℕ := if k p = 0 then 0 else lo p / p
def b (p : ℕ) : ℕ := if k p = 0 then 0 else hi p / p + 1
def rep (p : ℕ) : ℕ := if k p = 0 then 0 else 232*b p/(100*p-232)+1

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def Check (p : ℕ) : Prop :=
  (k p ≠ 0 ↔ p.Prime ∧ 11 ≤ p) ∧
  (k p ≠ 0 → 2^(k p) ≤ p^16384 ∧ p^16384 < 2^(k p+1))

def D (m : ℕ) : ℕ := if m = 11 then 1138 else 1150

def Rows (p : ℕ) : Prop :=
  k p ≠ 0 →
    1000 * hi p ≤ 1000 * total a p + 2728*scale ∧
    1000 * total b p + 2728*scale ≤ D p * lo p ∧
    1000 * total b (p+1) + 2149*scale ≤ 1000 * lo p ∧
    896 * hi p ≤ 1000 * total a p + 2149*scale

instance (p : ℕ) : Decidable (Check p) := by unfold Check; infer_instance
instance (p : ℕ) : Decidable (Rows p) := by unfold Rows; infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem bounds : (List.range 318).all (fun p => decide (Check p)) = true := by
  decide +kernel

theorem rows : (List.range 318).all (fun p => decide (Rows p)) = true := by
  decide +kernel

theorem endpoints :
    5750*scale ≤ 1000*lo 317 ∧
    1000*hi 317 + 174*scale ≤ 1000*total a 318 + 2728*scale ∧
    1000*total b 318 + 2149*scale + 174*scale ≤ 1000*lo 317 ∧
    1000*total rep 318 + 9*scale ≤ 105*lo 11 := by
  decide +kernel

theorem check {p : ℕ} (hp : p < 318) : Check p :=
  of_decide_eq_true ((List.all_eq_true.mp bounds) p (List.mem_range.mpr hp))

theorem row {p : ℕ} (hp : p < 318) : Rows p :=
  of_decide_eq_true ((List.all_eq_true.mp rows) p (List.mem_range.mpr hp))

end Whole.Five
end PartFiveTable

/-! ## FiveRound -/
section PartFiveRound
/-! Conversion of the checked integer bounds into inequalities between
real logarithms, weights, and cumulative sums. -/
noncomputable section
namespace Whole.Five
open Real
open Whole.Large (cum repeated K)

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem log_bounds {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hn : p < 318) :
    (lo p:ℝ) ≤ scale*log p ∧ (scale:ℝ)*log p ≤ hi p := by
  obtain ⟨ha,hb⟩ := (check hn).2 ((check hn).1.mpr ⟨hp,hl⟩)
  have h1 : (2:ℝ)^(k p) ≤ (p:ℝ)^16384 := by exact_mod_cast ha
  have h2 : (p:ℝ)^16384 ≤ (2:ℝ)^(k p+1) := by exact_mod_cast hb.le
  have h3 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have H1 := Real.log_le_log (by positivity) h1
  have H2 := Real.log_le_log (by positivity) h2
  rw [log_pow, log_pow] at H1 H2
  have H3 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (k p))
  have H4 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) (k p+1))
  unfold lo scale hi
  push_cast at H1 H2 H4 ⊢
  have hn' := Nat.cast_nonneg (α:=ℝ) (k p)
  constructor <;> linarith only [H1,H2,H3,H4,hn']

private theorem floor_pair (n p : ℕ) (hp : 0 < p) :
    (↑(n/p):ℝ)*p ≤ n ∧ (n:ℝ) ≤ (↑(n/p+1):ℝ)*p := by
  have h : n < (n/p+1)*p := by rw [mul_comm]; exact Nat.lt_mul_div_succ n hp
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n p, by exact_mod_cast h.le⟩

theorem atoms {p : ℕ} (hn : p < 318) :
    (a p:ℝ) ≤ scale*Large.raw 11 p ∧ (scale:ℝ)*Large.raw 11 p ≤ b p ∧
      (scale:ℝ)*repeated p ≤ rep p := by
  by_cases h : k p = 0
  · have hf : ¬(p.Prime ∧ 11 ≤ p) := fun hh => (check hn).1.mpr hh h
    simp only [repeated,Large.raw,if_neg hf,a,b,rep,if_pos h]
    simp
  obtain ⟨hp,hp11⟩ := (check hn).1.mp h
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  obtain ⟨hlo,hhi⟩ := log_bounds hp hp11 hn
  have hl : (a p:ℝ) ≤ scale * Large.raw 11 p := by
    rw [a,if_neg h,Large.raw,if_pos ⟨hp,hp11⟩,← mul_div_assoc,le_div_iff₀ hp']
    exact (floor_pair (lo p) p hp.pos).1.trans hlo
  have hu : (scale:ℝ)*Large.raw 11 p ≤ b p := by
    rw [b,if_neg h,Large.raw,if_pos ⟨hp,hp11⟩,← mul_div_assoc,div_le_iff₀ hp']
    exact hhi.trans (floor_pair (hi p) p hp.pos).2
  refine ⟨hl,hu,?_⟩
  have hp11' : (11:ℝ) ≤ p := by exact_mod_cast hp11
  have ht : (232:ℝ) * b p ≤ (rep p:ℝ)*(100*p-232) := by
    have hx := (floor_pair (232*b p) (100*p-232) (by omega)).2
    rw [← show rep p = 232*b p/(100*p-232)+1 by exact if_neg h] at hx
    rw [Nat.cast_sub (by omega : 232 ≤ 100*p)] at hx
    push_cast at hx
    exact hx
  unfold repeated K
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < p-2.32)]
  linarith only [hu,ht]

theorem prefixes {n : ℕ} (hn : n ≤ 318) :
    (total a n:ℝ) ≤ scale*cum (Large.raw 11) n ∧
    (scale:ℝ)*cum (Large.raw 11) n ≤ total b n ∧
    (scale:ℝ)*cum repeated n ≤ total rep n := by
  induction n with
  | zero => simp [cum,total]
  | succ n ih =>
    obtain ⟨hl,hu,hr⟩ := ih (by omega)
    obtain ⟨ha,hb,hc⟩ := atoms (p:=n) (by omega)
    simp only [total,Large.cum_succ,Nat.cast_add,mul_add]
    exact ⟨add_le_add hl ha,add_le_add hu hb,add_le_add hr hc⟩

end Whole.Five
end
end PartFiveRound

/-! ## FiveFinite -/
section PartFiveFinite
/-! The two finite estimates for Lemma 5. These are kernel-checked propositions. -/
noncomputable section
namespace Whole.Five
open Real
open Whole.Large (cum repeated delta K T FiniteDisc FiniteRepeat)

/-- The cumulative mass through p−1. Using common horizontal bounds for the
four expressions removes the need to check all ordered pairs of primes. -/
def P (p : ℕ) : ℝ := cum (Large.raw 11) p

theorem row_bounds {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hn : p < 318) :
    log p ≤ P p + 2.728 ∧ P p + 2.728 ≤ (1+delta p)*log p ∧
    P (p+1) + 2.149 ≤ log p ∧ 0.896*log p ≤ P p + 2.149 := by
  obtain ⟨r₁,r₂,r₃,r₄⟩ := row hn ((check hn).1.mpr ⟨hp,hl⟩)
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr r₁
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr r₂
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr r₃
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr r₄
  push_cast at h₁ h₂ h₃ h₄
  obtain ⟨lo₁,hi₁⟩ := log_bounds hp hl hn
  obtain ⟨lo₂,hi₂,_⟩ := prefixes (n:=p) (by omega)
  have hi₃ := (prefixes (n:=p+1) hn).2.1
  have hD : (D p:ℝ) = 1000 * (1+delta p) := by
    unfold D delta
    split <;> norm_num
  have hu := h₂.trans (mul_le_mul_of_nonneg_left lo₁ (Nat.cast_nonneg _))
  rw [hD] at hu
  unfold P
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ scale_pos
  · linarith only [h₁,hi₁,lo₂]
  · linarith only [hu,hi₂]
  · linarith only [h₃,hi₃,lo₁]
  · linarith only [h₄,hi₁,lo₂]

set_option maxRecDepth 8000 in
private theorem prime317 : Nat.Prime 317 := by decide

theorem tail_bounds :
    1/T ≤ 0.174 ∧ T + 1/T ≤ P 318 + 2.728 ∧
    P 318 + 2.149 + 1/T ≤ T ∧ cum repeated 318 + 0.009 ≤ 0.105*log 11 := by
  obtain ⟨r₁,r₂,r₃,r₄⟩ := endpoints
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr r₁
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr r₂
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr r₃
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr r₄
  push_cast at h₁ h₂ h₃ h₄
  obtain ⟨lo₁,hi₁⟩ := log_bounds prime317 (by decide) (by decide)
  have lo₃ := (log_bounds (p:=11) (by decide) (by decide) (by decide)).1
  norm_num only [Nat.cast_ofNat] at lo₁ hi₁ lo₃
  obtain ⟨lo₂,hi₂,hu⟩ := prefixes (n:=318) le_rfl
  have hT : 5.75 ≤ T := by
    apply le_of_mul_le_mul_left _ scale_pos
    unfold T
    linarith only [h₁,lo₁]
  have hi : 1/T ≤ 0.174 := by
    rw [div_le_iff₀ (by linarith : 0 < T)]
    linarith
  have hd := mul_le_mul_of_nonneg_left hi scale_pos.le
  unfold T at hd
  refine ⟨hi,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ scale_pos
  · unfold P T
    linarith only [h₂,hi₁,hd,lo₂]
  · unfold P T
    linarith only [h₃,lo₁,hd,hi₂]
  · linarith only [h₄,lo₃,hu]

theorem finiteRepeat : FiniteRepeat := by
  obtain ⟨hi,_,_,hr⟩ := tail_bounds
  have h : K*(1+1/T)/(317-K) ≤ 0.009 := by
    unfold K
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 317-2.32)]
    linarith
  exact (add_le_add_right h _).trans hr

theorem finiteDisc (m : ℕ) (hm : m.Prime) (hl : 11 ≤ m) : FiniteDisc m (delta m) := by
  intro hn
  obtain ⟨_,hm₁,_,hm₂⟩ := row_bounds hm hl (by omega)
  refine ⟨?_,?_⟩
  · intro p hp hmp hpn
    obtain ⟨hp₁,_,hp₂,_⟩ := row_bounds hp (hl.trans hmp) (by omega)
    have h₁ : P p = P m + cum (Large.raw m) p := Large.cum_split hl hmp
    have h₂ : P (p+1) = P m + cum (Large.raw m) (p+1) := Large.cum_split hl (by omega)
    constructor
    · linarith only [hm₁,hp₁,h₁]
    · linarith only [hm₂,hp₂,h₂]
  · obtain ⟨_,ht₁,ht₂,_⟩ := tail_bounds
    have h₁ : P 318 = P m + cum (Large.raw m) 318 := Large.cum_split hl (by omega)
    constructor
    · linarith only [hm₁,ht₁,h₁]
    · linarith only [hm₂,ht₂,h₁]

end Whole.Five
end
end PartFiveFinite

/-! ## Five -/
section PartFive
/-! Lemma 5 with the prime-reciprocal estimate as its only analytic hypothesis.
No table estimates are needed as assumptions. -/
noncomputable section
namespace Whole.Five

theorem lemma5 (ros : Large.Rosser)
    {m r : ℕ} (hm : m.Prime) (h : 11 ≤ m)
    (hr : r.Prime) (hrm : r < m) (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    (2*(1+Large.delta m)-1.465)*Real.log m < Real.log r ∧
    ∀ j : ℕ,
      U m (j+1) 1 (1.465 * Real.log m) < U m j 1 (1.465 * Real.log m) ∧
      U m j 1 (2*(1+Large.delta m)*Real.log m) <
        U m (j+1) 1 (2*(1+Large.delta m)*Real.log m) :=
  Large.lemma5 ros finiteRepeat hm h (finiteDisc m hm h) hr hrm prev

theorem full_interval (rs : Large.RS)
    {m r : ℕ} (hm : m.Prime) (h : 11 ≤ m)
    (hr : r.Prime) (hrm : r < m) (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + Real.log r ∧
      ∀ ℓ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi :=
  Large.full_interval rs finiteRepeat hm h (finiteDisc m hm h) hr hrm prev

theorem theorem_one (ros : Large.Rosser) (expansion : Small.TailExpansion)
    (small : Small.FiniteSigns) {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) : Main s h hs :=
  Whole.theorem_one ⟨ros,finiteRepeat,finiteDisc,expansion,small⟩ hs hh

end Whole.Five
end
end PartFive

/-! ## FiveEnvelope -/
section PartFiveEnvelope
/-! A bounded-error weighted prime estimate suffices here. No asymptotic
error term or identification of a limiting constant is required. -/
noncomputable section
open Real Set Filter
namespace Whole.Five
open Whole.Large (cum repeated delta T K)

def Envelope : Prop := ∀ p : ℕ, p.Prime → 318 ≤ p →
  log p ≤ P p + 2.728 ∧ P (p+1) + 2.24 ≤ log p

private theorem anchors :
    T ≤ P 318 + 2.56 ∧ cum repeated 318 + 0.0098 ≤ 0.105 * log 11 := by
  have ha : 1000*hi 317 ≤ 1000*total a 318 + 2560*scale := by decide +kernel
  have hb : 10000*total rep 318 + 98*scale ≤ 1050*lo 11 := by decide +kernel
  have ha' := Nat.cast_le (α:=ℝ) |>.mpr ha
  have hb' := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast at ha' hb'
  have hp : Nat.Prime 317 := ((check (p:=317) (by decide)).1.mp (by decide +kernel)).1
  have hu := (log_bounds hp (by decide) (by decide)).2
  have hl := (log_bounds (p:=11) (by decide) (by decide) (by decide)).1
  norm_num only [Nat.cast_ofNat] at hu hl
  obtain ⟨hl',_,hr⟩ := prefixes (n:=318) le_rfl
  unfold P T
  constructor <;> apply le_of_mul_le_mul_left _ scale_pos
  · linarith only [hu,hl',ha']
  · linarith only [hr,hl,hb']

private theorem universal (E : Envelope) {p : ℕ} (hp : p.Prime) (h : 11 ≤ p) :
    log p ≤ P p + 2.728 ∧ P p + 2.728 ≤ (1+delta p)*log p ∧
    P (p+1) + 2.149 ≤ log p ∧ 0.896*log p ≤ P p + 2.149 := by
  by_cases hn : p < 318
  · exact row_bounds hp h hn
  obtain ⟨h₁,h₂⟩ := E p hp (by omega)
  have ht : T ≤ log p := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 317 ≤ p by omega))
  have hT : 5.74 ≤ T := by
    have ht' := (div_le_iff₀ (by linarith [Large.T_bounds.1] : 0 < T)).mp tail_bounds.1
    linarith
  have h3 : P p ≤ P (p+1) := by
    unfold P
    rw [Large.cum_succ]
    exact le_add_of_nonneg_right (Large.raw_nn _ _)
  have hd : delta p = 0.15 := by norm_num [delta,show p ≠ 11 by omega]
  rw [hd]
  exact ⟨h₁,by linarith,by linarith,by linarith⟩

variable {m r : ℕ}

theorem envelope_disc (E : Envelope) (hm : m.Prime) (hl : 11 ≤ m)
    (p : ℕ) (hp : p.Prime) (hle : m ≤ p) :
    log p-(1+delta m)*log m ≤ cum (Large.raw m) p ∧
    cum (Large.raw m) (p+1) ≤ log p-log m+0.104*log m := by
  obtain ⟨_,hm₁,_,hm₂⟩ := universal E hm hl
  obtain ⟨hp₁,_,hp₂,_⟩ := universal E hp (hl.trans hle)
  have h₁ : P p = P m + cum (Large.raw m) p := Large.cum_split hl hle
  have h₂ : P (p+1) = P m + cum (Large.raw m) (p+1) := Large.cum_split hl (by omega)
  constructor
  · linarith only [hm₁,hp₁,h₁]
  · linarith only [hm₂,hp₂,h₂]

open Whole.Large
theorem discrepancy (E : Envelope) (hm : m.Prime) (hl : 11 ≤ m) :
    Disc (Large.X m) (atom m 0) (delta m) := by
  have ha (p : ℕ) (h : 0 < atom m 0 p) : p.Prime ∧ m ≤ p := by
    by_contra hp
    simp [atom,hp] at h
  have H := log_pos_of_prime hm
  refine ⟨atom_nonneg _ _, fun p hp => X_ge_one hm (ha p hp).2, ?_,?_,?_⟩
  · intro p hp
    have h := (envelope_disc E hm hl p (ha p hp).1 (ha p hp).2).1
    rw [cum_atom]
    unfold Large.X
    field_simp
    linarith
  · intro p hp
    have h := (envelope_disc E hm hl p (ha p hp).1 (ha p hp).2).2
    rw [cum_atom]
    unfold Large.X
    field_simp
    linarith
  · intro t
    obtain ⟨N,hN⟩ := prime_unbounded m
      (fun p hp h => (envelope_disc E hm hl p hp h).1) (t*log m)
    exact ⟨N,by rw [cum_atom,le_div_iff₀ H]; exact hN⟩

private def Q (s : ℝ) := exp (-max (s-0.32) 0) + max (0.32-s) 0

private theorem Q_step {u v z : ℝ} (hu : u ≤ v) (hz : 0 ≤ z) (hv : v-0.32 ≤ z) :
    (v-u)*exp (-z) ≤ Q u - Q v := by
  let a := max (u-0.32) 0
  let b' := max (v-0.32) 0
  let c := max (0.32-u) 0
  let d := max (0.32-v) 0
  have hab : a ≤ b' := max_le_max (by linarith) le_rfl
  have hb : b' ≤ z := max_le hv hz
  have hcd : d ≤ c := max_le_max (by linarith) le_rfl
  have hid : v-u = (b'-a)+(c-d) := by
    dsimp [a,b',c,d]
    simp only [max_def]
    split_ifs <;> linarith
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b'-a)) (exp_pos (-b')).le
  rw [← Real.exp_add, show b'-a + -b' = -a by ring] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb)) (sub_nonneg.mpr hab)
  have h₃ := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
    (sub_nonneg.mpr hcd)
  rw [hid]
  change _ ≤ exp (-a)+c-(exp (-b')+d)
  linarith only [h₁,h₂,h₃]

private theorem Q_nn (s : ℝ) : 0 ≤ Q s :=
  add_nonneg (exp_pos _).le (le_max_right _ _)

private theorem prime_step (E : Envelope) (n : ℕ) (hn : 318 ≤ n) :
    repeated n ≤ K/(317-K) * (Q (cum (Large.raw 318) n) - Q (cum (Large.raw 318) (n+1))) := by
  rw [cum_succ]
  by_cases hp : n.Prime
  · have hm : 317 ≤ n := by omega
    have h1 : (317:ℝ) ≤ n := by exact_mod_cast hm
    have h2 : 0 < (n:ℝ) := by linarith
    have hk : 0 < 317-K := by unfold K; norm_num
    have hz : 0 ≤ log n - T := sub_nonneg.mpr (log_le_log (by norm_num) h1)
    have hv : cum (Large.raw 318) n + Large.raw 318 n - 0.32 ≤ log n - T := by
      rw [← cum_succ]
      have h₁ := (E n hp hn).2
      have h₂ : P (n+1) = P 318 + cum (Large.raw 318) (n+1) :=
        cum_split (by omega) (by omega)
      linarith only [h₁,h₂,anchors.1]
    have hq := Q_step (le_add_of_nonneg_right (Large.raw_nn 318 n)) hz hv
    rw [add_sub_cancel_left,neg_sub,Real.exp_sub,T,Real.exp_log (by norm_num),
      Real.exp_log h2] at hq
    have ht : Large.raw 11 n = Large.raw 318 n := by simp [Large.raw,hp,hn,show 11 ≤ n by omega]
    have he : 317/((317-K)*n) ≥ 1/((n:ℝ)-K) := by
      rw [ge_iff_le,div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [K_pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (div_pos K_pos hk).le)
    unfold repeated
    rw [ht]
    convert mul_le_mul_of_nonneg_left he (mul_nonneg K_pos.le (Large.raw_nn 318 n)) using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  · simp [repeated,Large.raw,hp]

theorem tail_prefix (E : Envelope) (N : ℕ) :
    cum repeated N ≤ 0.105*log 11 := by
  have hk : 0 < K/(317-K) := by norm_num [K]
  have hb : K*(1+0.32)/(317-K) = K/(317-K) * Q (cum (Large.raw 318) 318) := by
    have he : cum (Large.raw 318) 318 = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [Large.raw,not_le_of_gt (Finset.mem_range.mp hp)]
    have hi : (0:ℝ) ≤ 0.32 := by norm_num
    simp only [Q,he,zero_sub,sub_zero,max_eq_right (neg_nonpos.mpr hi),
      max_eq_left hi,neg_zero,Real.exp_zero]
    ring
  have f : cum repeated 318 + K*(1+0.32)/(317-K) ≤ 0.105*log 11 :=
    (add_le_add_right (show K*(1+0.32)/(317-K) ≤ 0.0098 by norm_num [K]) _).trans anchors.2
  rw [hb] at f
  by_cases hN : N ≤ 318
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      (fun n _ _ => repeated_nn n)).trans
      (le_trans (le_add_of_nonneg_right (mul_nonneg hk.le (Q_nn _))) f)
  have h : 318 ≤ N := by omega
  have aux : cum repeated N + K/(317-K) * Q (cum (Large.raw 318) N) ≤ 0.105*log 11 := by
    clear hN
    induction N, h using Nat.le_induction with
    | base => exact f
    | succ n hn ih =>
      rw [cum_succ repeated]
      linarith only [ih,prime_step E n hn]
  exact (le_add_of_nonneg_right (mul_nonneg hk.le (Q_nn _))).trans aux

theorem repeat_control (E : Envelope) (h : 11 ≤ m) : Repeats m := by
  have hm : 0 < log m := log_pos (by exact_mod_cast show 1 < m by omega)
  have hs := summable_of_sum_range_le repeated_nn (tail_prefix E)
  have hsum : ∑' p, repeated p ≤ 0.105*log 11 :=
    le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall (tail_prefix E))
  have hsa (i : ℕ) : Summable (fun p => atom m (i+1) p * K^(i+1)) := by
    have hn (i p : ℕ) := mul_nonneg (atom_nonneg m (i+1) p) (pow_nonneg K_pos.le (i+1))
    refine Summable.of_nonneg_of_le (hn i) ?_ (hs.div_const (log m))
    intro p
    exact le_trans (Finset.single_le_sum (fun k _ => hn k p)
      (Finset.mem_range.mpr (Nat.lt_succ_self i))) (repeat_row h p (i+1))
  constructor
  · intro i
    exact (summable_mul_right_iff (pow_ne_zero (i+1) K_pos.ne')).mp (hsa i)
  · intro j
    have hsj := summable_sum (s := Finset.range j) (fun i _ => hsa i)
    have he := hsj.tsum_le_tsum (fun p => repeat_row h p j) (hs.div_const (log m))
    rw [Summable.tsum_finsetSum (f := fun i p => atom m (i+1) p * K^(i+1))
      (fun i _ => hsa i)] at he
    simp only [tsum_mul_right] at he
    refine le_trans he ?_
    rw [tsum_div_const,div_le_iff₀ hm]
    exact hsum.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by norm_num) (by exact_mod_cast h)) (by norm_num))

theorem data (E : Envelope) (hm : m.Prime) (h : 11 ≤ m) : Data m (delta m) := by
  have hd := discrepancy E hm h
  have hr := repeat_control E h
  exact ⟨hm,⟨le_trans (by norm_num) (delta_bounds m).1,(delta_bounds m).2⟩,
    hd,hr,good_recip hm hd hr,renewal m⟩

theorem predecessor (E : Envelope) (hr : r.Prime) (hm : m.Prime) (hrm : r < m)
    (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) (hh : 317 < m) : m ≤ 2*r := by
  have hp : Nat.Prime 317 := ((check (p:=317) (by decide)).1.mp (by decide +kernel)).1
  have hr' : 317 ≤ r := le_of_not_gt (fun h => hh.not_ge (prev 317 hp h))
  have hz : cum (Large.raw (r+1)) m = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hn : ¬(p.Prime ∧ r+1 ≤ p) := fun he =>
      (Finset.mem_range.mp hp).not_ge (prev p he.1 he.2)
    exact if_neg hn
  have he : P m = P (r+1) + cum (Large.raw (r+1)) m := cum_split (by omega) hrm
  have hs := (universal E hm (by omega)).1
  have ht := (universal E hr (by omega)).2.2.1
  have h₀ : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hlog : log m ≤ log (2*(r:ℝ)) := by
    rw [Real.log_mul (by norm_num) h₀.ne']
    linarith only [he,hz,hs,ht,Real.log_two_gt_d9]
  have hle := (Real.log_le_log_iff (by exact_mod_cast hm.pos) (by positivity)).mp hlog
  exact_mod_cast hle

theorem envelope_interval (E : Envelope) (hm : m.Prime) (h : 11 ≤ m)
    (hr : r.Prime) (hrm : r < m) (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + log r ∧
      ∀ ℓ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi := by
  have hM := log_pos_of_prime hm
  have hd := mul_le_mul_of_nonneg_right (delta_bounds m).1 hM.le
  have hw := width hm hr (finite_width hm h prev) (predecessor E hr hm hrm prev)
  refine ⟨1.465*log m, 2*(1+delta m)*log m, by positivity, by linarith,
    by linarith,?_⟩
  have hlow : StrictAnti (fun j => U m j 1 (1.465*log m)) :=
    strictAnti_nat_of_succ_lt (fun j => ((data E hm h).signs j).1)
  have hhigh : StrictMono (fun j => U m j 1 (2*(1+delta m)*log m)) :=
    strictMono_nat_of_lt_succ (fun j => ((data E hm h).signs j).2)
  exact fun ℓ k hk => ⟨hlow hk,hhigh (show ℓ < k-1 by omega)⟩

end Whole.Five
end
end PartFiveEnvelope
