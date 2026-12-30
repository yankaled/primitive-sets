import KRank
import KProof
import KBasic
import KRankSeries
import KRankMob

/-! Delete the excluded primes and apply the cutoff at zero after
Möbius inversion. Enclose both rank series simultaneously. -/
namespace Whole.Grid.K
open Finset
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

private theorem rankSub (a b : ℕ) :
    (↑(Nat.sub a b):ℝ) = max 0 ((a:ℝ)-b) := by
  change (↑(a-b):ℝ) = _
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

theorem rankRad_eq : (rankRad:ℝ) = S * (3/2^224) := by
  change (↑(3 * 2^672 : ℕ):ℝ) = (↑(2^896 : ℕ):ℝ) * (3/2^224)
  norm_num

theorem rankClip_ok {a b : I} {x t : ℝ}
    (h : rankDiff a b x) (ht : t = -1 ∨ t = 1) :
    (rankClip a b).Ok (max 0 (x + t * (3/2^224))) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  have hAdd (c d : ℕ) : (↑(Nat.add c d):ℝ) = c + (d:ℝ) := Nat.cast_add c d
  unfold I.Ok rankClip
  simp only [rankSub,hAdd,mul_max_of_nonneg _ _ Spos.le,mul_zero]
  have hr := Nat.cast_nonneg (α:=ℝ) rankRad
  rcases ht with rfl|rfl <;> constructor <;> apply max_le_max le_rfl <;>
    linarith only [hu.1,hu.2,hv.1,hv.2,rankRad_eq,hr]

private theorem exclude3 (s : ℝ) : excluded 3 s = (2:ℝ)^(-s) := by
  norm_num [excluded,sum_range_succ,Nat.not_prime_zero,Nat.not_prime_one,show Nat.Prime 2 by decide]

private theorem exclude5 (s : ℝ) : excluded 5 s = (2:ℝ)^(-s) + (3:ℝ)^(-s) := by
  norm_num [excluded,sum_range_succ,Nat.not_prime_zero,Nat.not_prime_one,
    show Nat.Prime 2 by decide,show Nat.Prime 3 by decide,show ¬ Nat.Prime 4 by decide]

private theorem exclude7 (s : ℝ) : excluded 7 s =
    (2:ℝ)^(-s) + (3:ℝ)^(-s) + (5:ℝ)^(-s) := by
  norm_num [excluded,sum_range_succ,Nat.not_prime_zero,Nat.not_prime_one,
    show Nat.Prime 2 by decide,show Nat.Prime 3 by decide,show ¬ Nat.Prime 4 by decide,
    show Nat.Prime 5 by decide,show ¬ Nat.Prime 6 by decide]

variable {i : ℤ} {m : ℕ} {l r : ℕ → I}

private theorem prime_aux (p k : ℕ) (hr : (r p).Ok ((p:ℝ)^(-(1+time i)))) :
    ((r p).pow k).Ok ((p:ℝ)^(-frequency i k)) := by
  rw [frequency,show -((k:ℝ)*(1+time i)) = -(1+time i)*k by ring,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact hr.pow k

theorem rankExc_ok (hm : Small.Cutoff m)
    (hr : ∀ p : ℕ, p.Prime → p < 7 → (r p).Ok ((p:ℝ)^(-(1+time i)))) (k : ℕ) :
    (rankExc m r k).Ok (excluded m (frequency i k)) := by
  have h₂ := prime_aux 2 k (hr 2 (by decide) (by decide))
  have h₃ := prime_aux 3 k (hr 3 (by decide) (by decide))
  have h₅ := prime_aux 5 k (hr 5 (by decide) (by decide))
  push_cast at h₂ h₃ h₅
  rcases hm with rfl|rfl|rfl
  · rw [exclude3]
    exact h₂
  · rw [exclude5]
    exact h₂.add h₃
  · rw [exclude7]
    exact (h₂.add h₃).add h₅

theorem rankQ_ok (hm : Small.Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l k).LogOK (base i k - spread i k) ∧ (l k).LogOK (base i k + spread i k))
    (hr : ∀ p : ℕ, p.Prime → p < 7 → (r p).Ok ((p:ℝ)^(-(1+time i))))
    {t : ℝ} (ht : t = -1 ∨ t = 1) (a : ℕ) :
    (rankQ m l r (a+1)).Ok (max 0 (approxPower m i a + t * mobRadius (a+1) (spread i))) := by
  have hd := (rankMob_ok (Nat.succ_pos a) hl ht).minus (rankExc_ok hm hr (a+1))
  have he : approxPower m i a + t * mobRadius (a+1) (spread i) =
      mobEval (a+1) (base i) + t*mobWidth (a+1) (spread i) - excluded m (frequency i (a+1))
        + t*(3/2^224) := by
    unfold approxPower mobRadius
    ring
  rw [he]
  exact rankClip_ok hd ht

theorem rank_ok (hm : Small.Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l k).LogOK (base i k - spread i k) ∧ (l k).LogOK (base i k + spread i k))
    (hr : ∀ p : ℕ, p.Prime → p < 7 → (r p).Ok ((p:ℝ)^(-(1+time i))))
    (j : ℕ) (_hj : j ≤ 128) :
    (rank m l r j).Ok (series (lowerPower m i) j) ∧
    (rank m l r j).Ok (series (upperPower m i) j) := by
  constructor
  · refine rankSeq_ok (q:=rankQ m l r) (f:=lowerPower m i) ?_ j
    intro a
    simpa only [neg_one_mul,lowerPower,sub_eq_add_neg]
      using rankQ_ok hm hl hr (t:= -1) (Or.inl rfl) a
  · refine rankSeq_ok (q:=rankQ m l r) (f:=upperPower m i) ?_ j
    intro a
    simpa only [one_mul,upperPower]
      using rankQ_ok hm hl hr (t:=1) (Or.inr rfl) a

end Whole.Grid.K
