import XTable
import Expansion

/-! ## XRound -/
section PartXRound
noncomputable section
namespace Whole.XCert
open Real Whole.Small.Six

lemma sandwich (n d : ℕ) (hd : 0 < d) :
    (↑(n/d):ℝ)*d ≤ n ∧ (n:ℝ) ≤ (↑(n/d+1):ℝ)*d := by
  have h : n < (n/d+1)*d := by rw [mul_comm]; exact Nat.lt_mul_div_succ n hd
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n d, by exact_mod_cast h.le⟩

lemma harmonic_approx (n : ℕ) :
    (sum h n:ℝ) ≤ scale*(harmonic n:ℝ) ∧
    (scale:ℝ)*(harmonic n:ℝ) ≤ sum h n + (n:ℝ) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have hd : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    obtain ⟨hl,hu⟩ := sandwich scale (n+1) (by omega)
    have ha := (le_div_iff₀ hd).mpr hl
    have hb := (div_le_iff₀ hd).mpr hu
    rw [show scale/(n+1) = h n from rfl] at ha hb
    push_cast at ha hb
    rw [sum,harmonic_succ]
    push_cast
    rw [mul_add,←div_eq_mul_inv]
    constructor <;> linarith only [ha,hb,ih.1,ih.2]

lemma gamma : 0.5761 < Zeta.γ ∧ Zeta.γ < 0.5783 := by
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr harmonic_bounds.1
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr harmonic_bounds.2
  have h₃ := (harmonic_approx 511).1
  have h₄ := (harmonic_approx 512).2
  unfold scale at h₁ h₂ h₃ h₄
  push_cast at h₁ h₂ h₃ h₄
  have e : Real.log 512 = (9:ℝ) * Real.log 2 := by
    rw [show (512:ℝ) = 2^9 by norm_num,Real.log_pow]
    norm_num
  constructor
  · apply lt_trans _ (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 511)
    rw [Real.eulerMascheroniSeq,show ((511:ℕ):ℝ) + 1 = 512 by norm_num,e]
    linarith only [h₁,h₃,Real.log_two_lt_d9]
  · apply lt_trans (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 512)
    rw [Real.eulerMascheroniSeq',if_neg (by decide),show ((512:ℕ):ℝ) = 512 by norm_num,e]
    linarith only [h₂,h₄,Real.log_two_gt_d9]

lemma log_bounds {p : ℕ} (hp : p.Prime) (hn : p < 2048) :
    (lo p:ℝ) ≤ scale*(2*log p) ∧ (scale:ℝ)*(2*log p) ≤ hi p := by
  obtain ⟨ha,hb⟩ := (check hn).2 ((check hn).1.mpr hp)
  have h1 : (2:ℝ)^(bits p) ≤ (p:ℝ)^2048 := by exact_mod_cast ha
  have h2 : (p:ℝ)^2048 ≤ (2:ℝ)^(bits p+1) := by exact_mod_cast hb.le
  have h3 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have H1 := Real.log_le_log (by positivity) h1
  have H2 := Real.log_le_log (by positivity) h2
  rw [log_pow, log_pow] at H1 H2
  have H3 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (bits p))
  have H4 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) (bits p+1))
  unfold lo scale hi
  push_cast at H1 H2 H4 ⊢
  have hn' := Nat.cast_nonneg (α:=ℝ) (bits p)
  constructor <;> linarith only [H1,H2,H3,H4,hn']

lemma quotient {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hn : p < 2048) :
    (↑(lo p/d):ℝ) ≤ scale * (2*log p/(d:ℝ)) ∧
    (scale:ℝ)*(2*log p/(d:ℝ)) ≤ ↑(hi p/d+1) := by
  have hd' := Nat.cast_pos (α:=ℝ) |>.mpr hd
  rw [←mul_div_assoc,le_div_iff₀ hd',div_le_iff₀ hd']
  exact ⟨(sandwich _ _ hd).1.trans (log_bounds hp hn).1,
    (log_bounds hp hn).2.trans (sandwich _ _ hd).2⟩

lemma entry {m p : ℕ} (hm : 3 ≤ m) (hn : p < 2048) :
    (plusL m p:ℝ) - (minusH m p:ℝ) ≤ scale * xentry m p ∧
    (scale:ℝ)*xentry m p ≤ (plusH m p:ℝ) - (minusL m p:ℝ) := by
  unfold xentry plusL plusH minusH minusL
  by_cases he : bits p = 0
  · have hx : ¬ p.Prime := fun h => (check hn).1.mpr h he
    simp [he,hx]
  have hp := (check hn).1.mp he
  have hp' := hp.two_le
  rcases le_or_gt m p with hl|hl
  · have hd : 0 < den p := Nat.mul_pos (by omega) (by omega)
    have hb := quotient hd hp hn
    have hd' : (den p:ℝ) = (p-1)*(p-2:ℝ) := by
      rw [den,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub hp']
      norm_num
    rw [hd'] at hb
    simp only [he,hp,hl,not_lt.mpr hl,or_true,or_false,if_true,if_false,Nat.cast_zero,zero_sub,
      neg_div,mul_neg,neg_le_neg_iff]
    exact hb.symm
  · have hb := quotient (show 0 < p-1 by omega) hp hn
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hb
    simp only [he,hp,hl,not_le.mpr hl,or_true,or_false,if_true,if_false,Nat.cast_zero,sub_zero]
    exact hb

end Whole.XCert
end
end PartXRound

/-! ## XRest -/
section PartXRest
noncomputable section
namespace Whole.XCert
open Whole.Small Whole.Small.Six Real Filter Finset

def major (n : ℕ) := 2*(log n + 1) / ((n:ℝ)-2)

lemma telescopes {n : ℕ} (hn : 2048 ≤ n) :
    2 * log n / (((n:ℝ)-1)*(n-2)) ≤ major n - major (n+1) := by
  have hp : (2048:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < (n:ℝ)-1 := by linarith
  have hb : 0 < (n:ℝ)-2 := by linarith
  have hc : 0 < (n:ℝ) := by linarith
  have hd : log ((n:ℝ)+1) - log n ≤ 1/(n:ℝ) := by
    rw [← Real.log_div (by positivity) hc.ne']
    have he := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/n)
    rw [add_div,div_self hc.ne'] at he ⊢
    linarith
  have hu := (mul_le_mul_of_nonneg_left hd hb.le).trans
    (show ((n:ℝ)-2)*(1/n) ≤ 1 by field_simp; linarith)
  unfold major
  push_cast
  rw [show (n:ℝ)+1-2 = n-1 by ring]
  field_simp
  linarith

lemma tail_entry {n m : ℕ} (hm : Cutoff m) (hn : 2048 ≤ n) :
    major (n+1) - major n ≤ xentry m n ∧ xentry m n ≤ 0 := by
  have h := telescopes hn
  have hp : (2048:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ 2 * log n / (((n:ℝ)-1)*(n-2)) :=
    div_nonneg (by have := log_natCast_nonneg n; positivity)
      (mul_nonneg (by linarith) (by linarith))
  have he : m ≤ n := by rcases hm with rfl|rfl|rfl <;> omega
  unfold xentry
  rw [if_pos he,neg_div]
  split <;> constructor <;> linarith

lemma initial_major : major 2048 < 0.0085 := by
  unfold major
  push_cast
  rw [show log 2048 = (11:ℝ)*log 2 by
    rw [show (2048:ℝ) = 2^11 by norm_num,log_pow]; norm_num]
  linarith [Real.log_two_lt_d9]

lemma tail {m : ℕ} (hm : Cutoff m) :
    -0.0085 ≤ ∑' n : ℕ, xentry m (n+2048) ∧
    (∑' n : ℕ, xentry m (n+2048)) ≤ 0 := by
  refine ⟨?_,tsum_nonpos fun n => (tail_entry hm (by omega)).2⟩
  apply ge_of_tendsto' ((summable_nat_add_iff 2048).mpr (xentry_sum hm)).hasSum.tendsto_sum_nat
  intro N
  have hs : (∑ n ∈ range N, (major (n+1+2048) - major (n+2048))) ≤
      ∑ n ∈ range N, xentry m (n+2048) := by
    apply sum_le_sum
    intro n _
    rw [show n+1+2048 = n+2048+1 by omega]
    exact (tail_entry hm (by omega)).1
  refine le_trans ?_ hs
  rw [sum_range_sub (fun n => major (n+2048))]
  have hp : (2048:ℝ) ≤ (↑(N+2048:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have h0 : 0 ≤ major (N+2048) :=
    div_nonneg (by have := log_natCast_nonneg (N+2048); positivity) (by linarith)
  rw [Nat.zero_add]
  linarith [initial_major]

end Whole.XCert
end
end PartXRest

/-! ## XFinal -/
section PartXFinal
noncomputable section
namespace Whole.XCert
open Whole.Small Whole.Small.Six Finset

lemma prefixes {m n : ℕ} (hm : 3 ≤ m) (hn : n ≤ 2048) :
    (sum (plusL m) n:ℝ) - (sum (minusH m) n:ℝ) ≤ scale * ∑ p ∈ range n, xentry m p ∧
    (scale:ℝ)*(∑ p ∈ range n, xentry m p) ≤ (sum (plusH m) n:ℝ) - (sum (minusL m) n:ℝ) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    obtain ⟨ha,hb⟩ := entry hm (p:=n) (by omega)
    simp only [sum,sum_range_succ,Nat.cast_add,mul_add]
    constructor <;> linarith only [hl,hu,ha,hb]

lemma certified {m a b : ℕ} (hm : Cutoff m) (ht : Test m a b) :
    (a:ℝ)/1000 + 0.1437 < Small.Six.X m ∧ Small.Six.X m < (b:ℝ)/1000 + 0.1566 := by
  have hm' : 3 ≤ m := by rcases hm with rfl|rfl|rfl <;> decide
  have hl := Nat.cast_le (α:=ℝ) |>.mpr ht.1
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ht.2
  obtain ⟨ha,hb⟩ := prefixes hm' (n:=2048) le_rfl
  obtain ⟨hc,hd⟩ := tail hm
  obtain ⟨he,hf⟩ := gamma
  unfold scale at hl hu ha hb
  push_cast at hl hu ha hb
  unfold Small.Six.X
  rw [← (xentry_sum hm).sum_add_tsum_nat_add 2048]
  constructor <;> linarith only [hl,hu,ha,hb,hc,hd,he,hf]

theorem ranges : ∀ m, Cutoff m → Xrange m (Small.Six.X m) := by
  intro m hm
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    obtain ⟨ha,hb⟩ := certified hm three
    push_cast at ha hb
    constructor <;> linarith
  · rintro rfl
    obtain ⟨ha,hb⟩ := certified hm five
    push_cast at ha hb
    constructor <;> linarith
  · rintro rfl
    obtain ⟨ha,hb⟩ := certified hm seven
    push_cast at ha hb
    constructor <;> linarith

end Whole.XCert
end
end PartXFinal
