import Eta
import GridEvaluation

/-! Reduce the remaining numerical test to finite sums and elementary
real functions. The lower endpoint of an Euler transform of length
400 provides each approximate log zeta. -/
noncomputable section
namespace Whole.Grid
open Real Small

def lowerLog (s : ℝ) := log (etaSum s 400 / (1-(2:ℝ)^(1-s)))
def logGap (s : ℝ) :=
  log ((etaSum s 400 + 1/2^400) / (1-(2:ℝ)^(1-s))) - lowerLog s

def frequency (i : ℤ) (k : ℕ) := (k:ℝ) * (1+time i)
def base (i : ℤ) (k : ℕ) : ℝ :=
  if i ≤ -1680 then if k = 1 then -((i:ℝ)/14) else lowerLog k
  else lowerLog (frequency i k)
def spread (i : ℤ) (k : ℕ) : ℝ :=
  if i ≤ -1680 then if k = 1 then time i else 3*k*exp (-120) + logGap k
  else logGap (frequency i k)

lemma finite_log {s : ℝ} (hs : 1 < s) : |logZeta s - lowerLog s| ≤ logGap s := by
  have h := eta_log_bounds hs (by decide : 0 < 400)
  unfold logGap lowerLog
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact sub_le_sub h.2 le_rfl

lemma frequency_bound (i : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    |logZeta (frequency i k) - base i k| ≤ spread i k := by
  unfold base spread frequency
  by_cases hi : i ≤ -1680
  · rw [if_pos hi,if_pos hi]
    have hx : (i:ℝ)/14 ≤ -120 := by
      have hi' : (i:ℝ) ≤ -1680 := by exact_mod_cast hi
      linarith
    by_cases he : k = 1
    · rw [if_pos he,if_pos he,he,Nat.cast_one,one_mul,sub_neg_eq_add]
      exact logZeta_pole (by linarith)
    rw [if_neg he,if_neg he]
    have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
    exact (abs_sub_le _ (logZeta k) _).trans
      (add_le_add (logZeta_integer (by omega : 2 ≤ k) hx) (finite_log hk'))
  rw [if_neg hi,if_neg hi]
  exact finite_log (scaled_gt (lt_add_of_pos_right _ (pos_time i)) hk)

def approxPower (m : ℕ) (i : ℤ) (a : ℕ) :=
  mobEval (a+1) (base i) - excluded m (frequency i (a+1))
def lowerPower (m : ℕ) (i : ℤ) (a : ℕ) :=
  max 0 (approxPower m i a - mobRadius (a+1) (spread i))
def upperPower (m : ℕ) (i : ℤ) (a : ℕ) :=
  max 0 (approxPower m i a + mobRadius (a+1) (spread i))

lemma widen (m : ℕ) (i : ℤ) (a : ℕ) :
    lowerPower m i a ≤ model m (time i) (-radius) a ∧
    model m (time i) radius a ≤ upperPower m i a := by
  obtain ⟨hl,hu⟩ := abs_le.mp (mob_sum_eval (Nat.succ_pos a)
    (v:=base i) (e:=spread i) (t:=time i) (fun k hk _ => frequency_bound i k hk))
  unfold lowerPower upperPower model approxPower frequency mobRadius radius
  constructor <;> apply max_le_max le_rfl <;> linarith only [hl,hu]

def approxValue (p : ℤ → ℕ → ℝ) (h : ℝ) (j : ℕ) :=
  ∑ i ∈ window, elem h i * series (p i) j

def Within (m : ℕ) (h : ℝ) (j c : ℕ) : Prop :=
  (c:ℝ)-1 ≤ scale * approxValue (lowerPower m) h j ∧
  (scale:ℝ) * approxValue (upperPower m) h j ≤ (c:ℝ)+1

lemma Within.certified {m j c : ℕ} {h : ℝ} (hc : Within m h j c) : Certified m h j c := by
  have hp : 0 ≤ (scale:ℝ) := Nat.cast_nonneg _
  constructor
  · refine hc.1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hp)
    intro i _
    exact mul_le_mul_of_nonneg_left
      (series_bounds j (fun _ _ => le_max_left ..) (fun a _ => (widen m i a).1)).2 (pos_elem h i).le
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hp) hc.2
    intro i _
    exact mul_le_mul_of_nonneg_left
      (series_bounds j (fun _ _ => le_max_left ..) (fun a _ => (widen m i a).2)).2 (pos_elem h i).le

def WithinRow (m i : ℕ) (l u : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 128 → Within m l j (L i j) ∧ Within m u j (H i j)

structure Elementary : Prop where
  short : ∀ i : ℕ, i < 8 → WithinRow 3 i (initial i) (initial i + 0.69)
  long : ∀ m : ℕ, Cutoff m → WithinRow m (band m) (lo m) (hi m)

theorem elementary_arithmetic (he : Elementary) : Arithmetic := by
  have h (m i : ℕ) (l u : ℝ) (hx : WithinRow m i l u) : RangeRow m i l u :=
    fun j hj => ⟨(hx j hj).1.certified,(hx j hj).2.certified⟩
  exact ⟨fun i hi => h _ _ _ _ (he.short i hi),fun m hm => h _ _ _ _ (he.long m hm)⟩
end Whole.Grid
