import KRank
import KProof
import KBasic

/-! The scalar recurrence computes a shifted convolution. Each numerator
uses two factors of S. Only the final division discards precision. -/
namespace Whole.Grid.K
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000
open Finset

def rankRawMul (a b : I) : I := ⟨a.lo*b.lo,a.hi*b.hi⟩

theorem rankRawMul_ok {a b : I} {x y : ℝ} (ha : a.Ok x) (hb : b.Ok y) :
    (rankRawMul a b).Ok (S*(x*y)) := by
  change ((↑(a.lo*b.lo):ℝ) ≤ S*(S*(x*y))) ∧
    ((S:ℝ)*(S*(x*y)) ≤ ↑(a.hi*b.hi))
  rw [Nat.cast_mul,Nat.cast_mul,show (S:ℝ)*(S*(x*y)) = (S*x)*(S*y) by ring]
  exact ⟨mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg Spos.le ha.nn),
    mul_le_mul ha.2 hb.2 (mul_nonneg Spos.le hb.nn) ((mul_nonneg Spos.le ha.nn).trans ha.2)⟩

def rankCorrBox (q : ℕ → I) (n k : ℕ) : I :=
  ⟨rankCorr Nat.div (fun j => (q j).lo) n (k+1),
   rankCorr up (fun j => (q j).hi) n (k+1)⟩

noncomputable def rankCorrReal (f : ℕ → ℝ) (n k : ℕ) :=
  ∑ a ∈ range (n+1), series f (n-a) * f (k+a)

theorem rankCorrReal_succ (f : ℕ → ℝ) (n k : ℕ) :
    rankCorrReal f (n+1) k = series f (n+1) * f k + rankCorrReal f n (k+1) := by
  unfold rankCorrReal
  rw [Finset.sum_range_succ',add_comm]
  simp only [Nat.sub_zero,Nat.add_zero,Nat.succ_sub_succ_eq_sub]
  congr 1
  exact sum_congr rfl fun a _ => by rw [show k+(a+1)=k+1+a by omega]

theorem rank_round_ok {a : I} {f : ℕ → ℝ} {n : ℕ}
    (ha : a.Ok (S*rankCorrReal f n 0)) :
    (a.div (S*(n+1))).Ok (series f (n+1)) := by
  have h := ha.div (S*(n+1)) (Nat.mul_pos S_pos (Nat.succ_pos _))
  rw [Nat.cast_mul,mul_div_mul_left _ _ Spos.ne'] at h
  rw [series]
  suffices rankCorrReal f n 0 = ∑ k ∈ range (n+1), f k * series f (n-k) by rwa [this] at h
  exact Finset.sum_congr rfl fun k _ => by rw [zero_add,mul_comm]

theorem rankCorr_ok {q : ℕ → I} {f : ℕ → ℝ}
    (hq : ∀ a : ℕ, (q (a+1)).Ok (f a)) (n k : ℕ) :
    (rankCorrBox q n k).Ok (S * rankCorrReal f n k) := by
  induction n generalizing k with
  | zero =>
    have he : rankCorrReal f 0 k = 1 * f k := by simp [rankCorrReal,series]
    rw [he]
    exact rankRawMul_ok unit_ok (hq k)
  | succ n ih =>
    rw [rankCorrReal_succ,mul_add]
    exact (rankRawMul_ok (rank_round_ok (ih 0)) (hq k)).add (ih (k+1))

theorem rankSeq_ok {q : ℕ → I} {f : ℕ → ℝ}
    (hq : ∀ a : ℕ, (q (a+1)).Ok (f a)) (n : ℕ) :
    (I.mk (rankSeq Nat.div (fun k => (q k).lo) n)
      (rankSeq up (fun k => (q k).hi) n)).Ok (series f n) := by
  cases n with
  | zero => rw [series]; exact unit_ok
  | succ n => exact rank_round_ok (rankCorr_ok hq n 0)

end Whole.Grid.K
