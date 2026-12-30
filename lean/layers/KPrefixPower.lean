import KPrefix
import KRankProof

/-! The pole-range powers vary only through the first logarithm, the
time-dependent width there, and the excluded primes. The common box handles
all three after subtracting the known shift in the first coordinate. -/
namespace Whole.Grid.K
open Finset Real
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

variable {n m : ℕ} {t : I} {l : ℕ → I}

noncomputable def poleShift (n : ℕ) : ℝ := ((4200-n:ℕ):ℝ)/14
noncomputable def shiftedBase (n d : ℕ) : ℝ :=
  base ((n:ℤ)-5880) d - (if d=1 then poleShift n else 0)

noncomputable def polePower (m n : ℕ) (s : ℝ) (a : ℕ) : ℝ :=
  max 0 (approxPower m ((n:ℤ)-5880) a + s * mobRadius (a+1) (spread ((n:ℤ)-5880)) -
    (if a=0 then poleShift n else 0))

theorem pole_time (hn : n ≤ 4200) : time ((n:ℤ)-5880) ≤ time (-1680) := by
  unfold time
  apply Real.exp_le_exp.mpr
  have h : (n:ℝ) ≤ 4200 := by exact_mod_cast hn
  push_cast
  linarith

theorem prefixFactor_ok (ht : t.Ok (time (-1680))) {x : ℝ}
    (hx : 0 ≤ x) (hu : x ≤ 5*time (-1680)) : (prefixFactor t).Ok (exp (-x)) := by
  have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) Spos.le
  have hb := mul_le_mul_of_nonneg_left hu Spos.le
  have hc := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  change (↑(Nat.sub S (Nat.mul 5 t.hi)):ℝ) ≤ S*exp (-x) ∧ (S:ℝ)*exp (-x) ≤ S
  refine ⟨?_,mul_le_of_le_one_right Spos.le hc⟩
  have he : Nat.sub S (Nat.mul 5 t.hi) = S - 5*t.hi := rfl
  rw [he]
  rcases le_total (5*t.hi) S with h|h
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [ha,hb,ht.2]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg Spos.le (Real.exp_pos _).le

theorem prefixPrime_ok (ht : t.Ok (time (-1680))) (hn : n ≤ 4200)
    (p : ℕ) (hp : p.Prime) (h : p < 7) :
    (prefixPrime t p).Ok ((p:ℝ)^(-(1+time ((n:ℤ)-5880)))) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h₁ : log p ≤ 5 := (log_le_sub_one_of_pos hp').trans
    (by linarith [show (p:ℝ) ≤ 6 by exact_mod_cast (show p ≤ 6 by omega)])
  have hx := pos_time ((n:ℤ)-5880)
  have h₂ := mul_le_mul h₁ (pole_time hn) hx.le (by norm_num)
  have h₃ := mul_nonneg (log_natCast_nonneg p) hx.le
  rw [Real.rpow_def_of_pos hp',show log p * (-(1+time ((n:ℤ)-5880))) =
      -(log p * time ((n:ℤ)-5880)) + -log p by ring,
    Real.exp_add,Real.exp_neg (log p),Real.exp_log hp',← div_eq_mul_inv]
  exact (prefixFactor_ok ht h₃ h₂).div p hp.pos

private theorem between_logs {a : I} {v w x : ℝ} (hv : a.LogOK v)
    (hw : a.LogOK w) (h₁ : v ≤ x) (h₂ : x ≤ w) : a.LogOK x :=
  ⟨hv.1.trans (mul_le_mul_of_nonneg_left (add_le_add_left h₁ 1) Spos.le),
    (mul_le_mul_of_nonneg_left (add_le_add_left h₂ 1) Spos.le).trans hw.2⟩

theorem shiftedBase_ok (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l k).LogOK (base (-1680) k - spread (-1680) k) ∧
      (l k).LogOK (base (-1680) k + spread (-1680) k))
    (hn : n ≤ 4200) (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 224) :
    (l d).LogOK (shiftedBase n d - spread ((n:ℤ)-5880) d) ∧
    (l d).LogOK (shiftedBase n d + spread ((n:ℤ)-5880) d) := by
  have hi : (n:ℤ)-5880 ≤ -1680 := by omega
  by_cases he : d = 1
  · subst d
    have hb : shiftedBase n 1 = base (-1680) 1 := by
      simp only [shiftedBase,base,if_pos hi,if_pos le_rfl,if_pos rfl,poleShift,Nat.cast_sub hn]
      push_cast
      ring
    rw [hb]
    have he' : spread ((n:ℤ)-5880) 1 ≤ spread (-1680) 1 := by
      simpa only [spread,if_pos hi,if_pos le_rfl,if_pos rfl] using pole_time hn
    have hz : 0 ≤ spread ((n:ℤ)-5880) 1 := by
      simpa only [spread,if_pos hi,if_pos rfl] using (pos_time ((n:ℤ)-5880)).le
    obtain ⟨a,b⟩ := hl 1 hd hu
    constructor <;> apply between_logs a b <;> linarith only [hz,he']
  · simpa only [shiftedBase,base,spread,if_pos hi,if_pos le_rfl,if_neg he,sub_zero] using
      hl d hd hu

private def prefixMobPart (l : ℕ → I) (k sign n : ℕ) : I :=
  Nat.rec (motive := fun _ => I) ⟨0,0⟩
    (fun j z => z.add (rankTerm l k sign (Nat.succ j))) n

private theorem prefixMob {k : ℕ} (hk : 1 ≤ k)
    (hl : ∀ d : ℕ, 1 ≤ d → d ≤ 224 →
      (l d).LogOK (shiftedBase n d - spread ((n:ℤ)-5880) d) ∧
      (l d).LogOK (shiftedBase n d + spread ((n:ℤ)-5880) d))
    {s : ℝ} (hs : s = -1 ∨ s = 1) :
    rankDiff (rankMob l k 1) (rankMob l k 2)
      (mobEval k (shiftedBase n) + s * mobWidth k (spread ((n:ℤ)-5880))) := by
  rw [mobEval,mobWidth,Finset.mul_sum,← sum_add_distrib]
  suffices ∀ b : ℕ, b ≤ 224/k → rankDiff (prefixMobPart l k 1 b) (prefixMobPart l k 2 b)
      (∑ d ∈ Icc 1 b, ((ArithmeticFunction.moebius d:ℝ)*shiftedBase n (d*k)/d +
        s * (|(ArithmeticFunction.moebius d:ℝ)| * spread ((n:ℤ)-5880) (d*k)/d))) from this _ le_rfl
  intro b hb
  induction b with
  | zero =>
    rw [show Icc 1 (0:ℕ) = ∅ by decide,sum_empty]
    exact rankDiff.zero
  | succ b ih =>
    have hu := (Nat.mul_le_mul_right k hb).trans (Nat.div_mul_le_self 224 k)
    have hu' : b+1 ≤ 224 := (Nat.le_mul_of_pos_right (b+1) hk).trans hu
    rw [sum_Icc_succ_top (by omega)]
    exact (ih (by omega)).add (rankTerm_ok (Nat.succ_pos _) hu'
      (hl ((b+1)*k) (Nat.mul_pos (Nat.succ_pos _) hk) hu) hs)

theorem shifted_mob (n a : ℕ) :
    mobEval (a+1) (shiftedBase n) = mobEval (a+1) (base ((n:ℤ)-5880)) -
      (if a=0 then poleShift n else 0) := by
  cases a with
  | zero =>
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
    rw [mobEval,mobEval,← sum_sub_distrib,sum_eq_single_of_mem 1 (by decide)]
    · simp [shiftedBase]
    · intro d _ h
      simp [shiftedBase,h]
  | succ a =>
    rw [if_neg (Nat.succ_ne_zero _),sub_zero]
    apply sum_congr rfl
    intro d hd
    have h : d*(a+1+1) ≠ 1 := by
      have := Nat.le_mul_of_pos_left (a+1+1) (show 0 < d from (mem_Icc.mp hd).1)
      omega
    simp only [shiftedBase,if_neg h,sub_zero]

theorem polePower_ok (hm : Small.Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l k).LogOK (base (-1680) k - spread (-1680) k) ∧
      (l k).LogOK (base (-1680) k + spread (-1680) k))
    (ht : t.Ok (time (-1680))) (hn : n ≤ 4200) {s : ℝ} (hs : s = -1 ∨ s = 1) (a : ℕ) :
    (rankQ m l (prefixPrime t) (a+1)).Ok (polePower m n s a) := by
  have h := (prefixMob (Nat.succ_pos a) (shiftedBase_ok hl hn) hs).minus
    (rankExc_ok hm (prefixPrime_ok ht hn) (a+1))
  rw [shifted_mob] at h
  unfold polePower
  convert rankClip_ok h hs using 1
  unfold approxPower mobRadius
  congr 1
  ring

end Whole.Grid.K
