import FixDefs
import FixProgram
import Elementary
import FixTransDefs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import FixRankDefs
import GridEvaluation
import FixZetaDefs
import EtaWeights
import ElementaryResult

/-! ## FixBox -/
section PartFixBox
namespace Whole.Grid.Fixed

lemma S_pos : 0 < S := by unfold S; positivity
lemma Spos : 0 < (S:ℝ) := by exact_mod_cast S_pos

lemma flo (a b : ℤ) (hb : 0 < b) : (↑(a/b):ℝ) * b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'
lemma cei (a b : ℤ) (hb : 0 < b) : (a:ℝ) ≤ (↑(-((-a)/b)):ℝ) * b := by
  have h := flo (-a) b hb
  push_cast at h ⊢
  linarith

variable {x y : ℝ} {a b : Box}

lemma int_ok (k : ℤ) : (int k).Ok k := by simp [int,Box.Ok]
lemma nat_ok (n : ℕ) : (nat n).Ok n := by simpa [nat] using int_ok n

lemma Box.Ok.add (ha : a.Ok x) (hb : b.Ok y) : (a.add b).Ok (x+y) := by
  simp only [Box.Ok, Box.add, Int.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma Box.Ok.neg (ha : a.Ok x) : a.neg.Ok (-x) := by
  simp only [Box.Ok, Box.neg, Int.cast_neg,mul_neg]
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩

lemma Box.Ok.sub (ha : a.Ok x) (hb : b.Ok y) : (a.sub b).Ok (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma Box.Ok.smul (ha : a.Ok x) (n : ℕ) : (a.smul n).Ok (x*n) := by
  simp only [Box.Ok, Box.smul, Int.cast_mul, Int.cast_natCast,←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right ha.1 (by positivity),mul_le_mul_of_nonneg_right ha.2 (by positivity)⟩

lemma Box.Ok.scale (ha : a.Ok x) (k : ℤ) : (a.scale k).Ok (x*k) := by
  unfold Box.scale
  split
  · rename_i hk
    have he : (k:ℝ) ≤ 0 := by exact_mod_cast hk.le
    simp only [Box.Ok,Int.cast_mul,←mul_assoc]
    exact ⟨mul_le_mul_of_nonpos_right ha.2 he,mul_le_mul_of_nonpos_right ha.1 he⟩
  rename_i hk
  have he : (0:ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
  simp only [Box.Ok,Int.cast_mul,←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right ha.1 he,mul_le_mul_of_nonneg_right ha.2 he⟩

lemma Box.Ok.clip (ha : a.Ok x) : a.clip.Ok (max 0 x) := by
  simp only [Box.Ok,Box.clip,Int.cast_max,Int.cast_zero,mul_max_of_nonneg _ _ Spos.le,mul_zero]
  exact ⟨max_le_max le_rfl ha.1,max_le_max le_rfl ha.2⟩

lemma Box.Ok.divN (ha : a.Ok x) (n : ℕ) (hn : 0 < n) : (a.divN n).Ok (x/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl := flo a.lo n (by exact_mod_cast hn)
  have hu := cei a.hi n (by exact_mod_cast hn)
  rw [Int.cast_natCast] at hl hu
  rw [Box.Ok,Box.divN, ←mul_div_assoc,le_div_iff₀ hn',div_le_iff₀ hn']
  exact ⟨hl.trans ha.1,ha.2.trans hu⟩

lemma Box.Ok.pos (ha : a.Ok x) (hl : 0 < a.lo) : 0 < x := by
  apply pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hl) ha.1) Spos.le

lemma Box.Ok.mulNN (ha : a.Ok x) (hb : b.Ok y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a.mulNN b).Ok (x*y) := by
  have hl := flo (max 0 a.lo * max 0 b.lo) S S_pos
  have hu := cei (a.hi*b.hi) S S_pos
  have al : max 0 (a.lo:ℝ) ≤ S*x := max_le (mul_nonneg Spos.le hx) ha.1
  have bl : max 0 (b.lo:ℝ) ≤ S*y := max_le (mul_nonneg Spos.le hy) hb.1
  rw [Int.cast_mul,Int.cast_max,Int.cast_max,Int.cast_zero] at hl
  rw [Int.cast_mul] at hu
  have h1 := hl.trans (mul_le_mul al bl (le_max_left ..) (mul_nonneg Spos.le hx))
  have h2 := (mul_le_mul ha.2 hb.2 (mul_nonneg Spos.le hy)
    ((mul_nonneg Spos.le hx).trans ha.2)).trans hu
  constructor
  · apply le_of_mul_le_mul_right _ Spos
    exact h1.trans_eq (by ring)
  · apply le_of_mul_le_mul_right _ Spos
    exact (show (S:ℝ)*(x*y)*S = S*x*(S*y) by ring).trans_le h2

lemma Box.Ok.powNN (ha : a.Ok x) (n : ℕ) (hx : 0 ≤ x) : (a.powNN n).Ok (x^n) := by
  induction n with
  | zero => simpa [Box.powNN] using nat_ok 1
  | succ n ih =>
    rw [Box.powNN,pow_succ]
    exact ih.mulNN ha (pow_nonneg hx n) hx

lemma Box.Ok.divNN (ha : a.Ok x) (hb : b.Ok y) (hx : 0 ≤ x) (hp : 0 < b.lo) :
    (a.divNN b).Ok (x/y) := by
  have hy := hb.pos hp
  have hhi := (mul_pos Spos hy).trans_le hb.2
  have hl := flo (max 0 a.lo * S) b.hi (by exact_mod_cast hhi)
  have hu := cei (a.hi*S) b.lo hp
  have al : max 0 (a.lo:ℝ) ≤ S*x := max_le (mul_nonneg Spos.le hx) ha.1
  rw [Int.cast_mul,Int.cast_max,Int.cast_zero] at hl
  rw [Int.cast_mul] at hu
  have hlo : (0:ℝ) < b.lo := by exact_mod_cast hp
  have hv := (mul_le_mul_of_nonneg_right ha.2 Spos.le).trans hu
  have h0 := mul_nonneg (mul_nonneg Spos.le hx) Spos.le
  have hl' := hl.trans (mul_le_mul_of_nonneg_right al Spos.le)
  rw [Box.Ok,Box.divNN,←mul_div_assoc,le_div_iff₀ hy,div_le_iff₀ hy]
  constructor
  · let w : ℝ := ↑(max 0 a.lo * S / b.hi)
    rcases le_total 0 w with hw|hw
    · apply le_of_mul_le_mul_right _ Spos
      exact (show w*y*S = w*(S*y) by ring).trans_le
        ((mul_le_mul_of_nonneg_left hb.2 hw).trans hl')
    exact (mul_nonpos_of_nonpos_of_nonneg hw hy.le).trans (mul_nonneg Spos.le hx)
  · apply le_of_mul_le_mul_right _ Spos
    have h := mul_le_mul_of_nonneg_left hb.1 (nonneg_of_mul_nonneg_left (h0.trans hv) hlo)
    exact (hv.trans h).trans_eq (by ring)

private lemma between {u v x z l h : ℝ} (hu : u ≤ x) (hv : x ≤ v)
    (ha : l ≤ u*z ∧ u*z ≤ h) (hb : l ≤ v*z ∧ v*z ≤ h) :
    l ≤ x*z ∧ x*z ≤ h := by
  rcases le_total 0 z with hz|hz
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hu hz),(mul_le_mul_of_nonneg_right hv hz).trans hb.2⟩
  exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hv hz),(mul_le_mul_of_nonpos_right hu hz).trans ha.2⟩

lemma Box.Ok.mul (ha : a.Ok x) (hb : b.Ok y) : (a.mul b).Ok (x*y) := by
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let u := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have h : (l:ℝ) ≤ S*x*(S*y) ∧ (S:ℝ)*x*(S*y) ≤ u := by
    refine between ha.1 ha.2 ?_ ?_
    all_goals
      rw [mul_comm _ ((S:ℝ)*y)]
      apply between hb.1 hb.2
      all_goals
        rw [mul_comm]
        unfold l u
        simp only [Int.cast_min, Int.cast_max, Int.cast_mul]
        constructor <;> order
  constructor
  · apply le_of_mul_le_mul_right _ Spos
    exact ((flo l S S_pos).trans h.1).trans_eq (by ring)
  · apply le_of_mul_le_mul_right _ Spos
    exact (show (S:ℝ)*(x*y)*S = S*x*(S*y) by ring).trans_le (h.2.trans (cei u S S_pos))

end Whole.Grid.Fixed
end PartFixBox

/-! ## FixSound -/
section PartFixSound
namespace Whole.Grid.Fixed
open Finset Small

lemma fetch {N : ℕ} (f : Fin N → Box) (n : ℕ) (hn : n < N) :
    rankGet (Array.ofFn f) n = f ⟨n,hn⟩ := by
  rw [rankGet,Array.getElem?_eq_getElem (by simpa using hn),Array.getElem_ofFn]
  rfl

lemma fetch_flat {k j : ℕ} (hk : k < 22) (hj : j ≤ 128) (f : ℕ → Box) :
    rankGet (tabulate f) (flat k j) = f (flat k j) := by
  unfold tabulate
  exact fetch _ _ (by unfold flat; omega)

noncomputable def point (p : ℕ → ℤ → ℕ → ℝ) (k j : ℕ) (i : ℤ) :=
  elem ((height k:ℝ)/100) i * series (p (cutoff k) i) j

def Good (f : ℕ → ℤ → ℕ → ℝ) : Prop :=
  ∀ i v, step i = some v → ∀ k : ℕ, k < 22 → ∀ j : ℕ, j ≤ 128 →
    (rankGet v (flat k j)).Ok (point f k j i)

theorem sum_ok {f : ℕ → ℤ → ℕ → ℝ} (hf : Good f)
    {k j : ℕ} (hk : k < 22) (hj : j ≤ 128) (a : ℤ) (n : ℕ)
    {v : Array Box} (hv : totals a n = some v) :
    (rankGet v (flat k j)).Ok (∑ i ∈ range n, point f k j (a+i)) := by
  induction n generalizing v with
  | zero =>
    simp only [totals,Option.some.injEq] at hv
    subst v
    rw [zeroTable,fetch_flat hk hj,sum_range_zero]
    simpa using nat_ok 0
  | succ n ih =>
    rw [totals] at hv
    obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp he
    rw [plus,fetch_flat hk hj,sum_range_succ]
    exact (ih hw).add (hf _ _ hy k hk j hj)

theorem total_ok {f : ℕ → ℤ → ℕ → ℝ} (hf : Good f)
    {k j : ℕ} (hk : k < 22) (hj : j ≤ 128)
    {v : Array Box} (hv : totals (-5880) 5965 = some v) :
    (rankGet v (flat k j)).Ok (approxValue (f (cutoff k)) ((height k:ℝ)/100) j) := by
  refine (show (∑ i ∈ range 5965, point f k j (-5880+i)) =
    approxValue (f (cutoff k)) ((height k:ℝ)/100) j from ?_) ▸ sum_ok hf hk hj _ _ hv
  exact sum_bij (fun i _ => -5880+(i:ℤ))
    (fun i hi => by rw [mem_range] at hi; rw [window,mem_Icc]; dsimp only; omega)
    (fun _ _ _ _ h => by dsimp only at h; omega)
    (fun z hz => by
      rw [window,mem_Icc] at hz
      refine ⟨(z+5880).toNat,mem_range.mpr (by omega),by dsimp only; omega⟩)
    (fun _ _ => rfl)

theorem fits_ok {v : Array Box} {k j : ℕ} {x y : ℝ} (hf : fits v k j = true)
    (hx : (rankGet v (flat k j)).Ok x) (hy : (rankGet v (flat k j)).Ok y) :
    (center k j:ℝ)-1 ≤ scale*x ∧ (scale:ℝ)*y ≤ (center k j:ℝ)+1 := by
  unfold fits at hf
  simp only [decide_eq_true_eq] at hf
  have hl := Int.cast_le (R:=ℝ) |>.mpr hf.1
  have hu := Int.cast_le (R:=ℝ) |>.mpr hf.2
  push_cast at hl hu
  have h1 := hl.trans (mul_le_mul_of_nonneg_right hx.1 (by positivity))
  have h2 := (mul_le_mul_of_nonneg_right hy.2 (by positivity)).trans hu
  constructor <;> apply le_of_mul_le_mul_right _ Spos <;> linarith only [h1,h2]

theorem heights :
    (∀ i : ℕ, i < 8 → (height (2*i):ℝ)/100 = initial i ∧
      (height (2*i+1):ℝ)/100 = initial i + 0.69) := by
  intro i hi
  interval_cases i <;> norm_num [height,ordinates,initial]

theorem sound (hl : Good lowerPower) (hu : Good upperPower) (he : verify = true) :
    Elementary := by
  unfold verify at he
  cases hv : totals (-5880) 5965 with
  | none => simp [hv] at he
  | some v =>
    change (totals (-5880) 5965).any test = true at he
    rw [hv] at he
    change test v = true at he
    have h (k : ℕ) (hk : k < 22) (j : ℕ) (hj : j ≤ 128) :
        Within (cutoff k) ((height k:ℝ)/100) j (center k j) := by
      have hf := List.all_eq_true.mp
        (List.all_eq_true.mp he k (List.mem_range.mpr hk)) j (List.mem_range.mpr (by omega))
      exact fits_ok hf (total_ok hl hk hj hv) (total_ok hu hk hj hv)
    constructor
    · intro i hi j hj
      have h1 := h (2*i) (by omega) j hj
      have h2 := h (2*i+1) (by omega) j hj
      rw [(heights i hi).1,cutoff,if_pos (by omega)] at h1
      rw [(heights i hi).2,cutoff,if_pos (by omega)] at h2
      exact ⟨h1,h2⟩
    · intro m hm j hj
      have hx : band m < 11 := by rcases hm with rfl|rfl|rfl <;> decide
      have e : cutoff (2*band m) = m ∧ cutoff (2*band m+1) = m ∧
          (height (2*band m):ℝ)/100 = lo m ∧ (height (2*band m+1):ℝ)/100 = hi m := by
        rcases hm with rfl|rfl|rfl <;> norm_num [cutoff,band,height,ordinates,lo,hi]
      have h1 := h (2*band m) (by omega) j hj
      have h2 := h (2*band m+1) (by omega) j hj
      rw [e.1,e.2.2.1] at h1
      rw [e.2.1,e.2.2.2] at h2
      exact ⟨h1,h2⟩

end Whole.Grid.Fixed
end PartFixSound

/-! ## FixTransExp -/
section PartFixTransExp
/-! The Horner polynomial is the Taylor polynomial with 56 terms.
Scaling the argument by 2^28 leaves a two-unit initial remainder. -/
noncomputable section
set_option exponentiation.threshold 1024
open Real Finset
namespace Whole.Grid.Fixed

def H (u : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 - u * H u (k+1) n / (k+1:ℕ)

lemma H_range {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) (k n : ℕ) :
    0 ≤ H u k n ∧ H u k n ≤ 1 := by
  induction n generalizing k with
  | zero => simp [H]
  | succ n ih =>
    obtain ⟨hp,hh⟩ := ih (k+1)
    rw [H]
    refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_),
      sub_le_self _ (by positivity)⟩
    exact (mul_le_one₀ h1 hp hh).trans (by push_cast; simp)

lemma H_eq (u : ℝ) (k n : ℕ) :
    (-u)^k / k.factorial * H u k n =
      ∑ i ∈ range (n+1), (-u)^(k+i) / (k+i).factorial := by
  induction n generalizing k with
  | zero => simp [H]
  | succ n ih =>
    rw [H,sum_range_succ']
    have hs : (∑ i ∈ range (n+1), (-u)^(k+(i+1)) / (k+(i+1)).factorial) =
        (∑ i ∈ range (n+1), (-u)^(k+1+i) / (k+1+i).factorial) := by
      exact sum_congr rfl (fun i _ => by rw [show k+(i+1) = k+1+i by omega])
    rw [Nat.add_zero,hs,← ih (k+1),Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hk : 0 < (k.factorial : ℝ) := by positivity
    field_simp
    ring

lemma H_zero (u : ℝ) (n : ℕ) :
    H u 0 n = ∑ i ∈ range (n+1), (-u)^i / i.factorial := by
  simpa using H_eq u 0 n

lemma H_error {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1/2^16) :
    |exp (-u) - H u 0 55| ≤ 2/(S:ℝ) := by
  have h := Real.exp_bound (show |-u| ≤ 1 by rw [abs_neg,abs_of_nonneg hu]; linarith)
    (show 0 < 56 by decide)
  rw [abs_neg,abs_of_nonneg hu] at h
  have hfac : (1:ℝ) ≤ (Nat.factorial 56:ℝ) := by
    exact_mod_cast Nat.factorial_pos 56
  have hc : ((Nat.succ 56:ℕ):ℝ) / (Nat.factorial 56 * (56:ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  rw [H_zero]
  exact h.trans ((mul_le_mul (pow_le_pow_left₀ hu h1 56) hc (by positivity) (by positivity)).trans_eq
    (by norm_num [S]))

lemma exp_small {x : ℝ} (hx : 896 ≤ x) : (S:ℝ)*exp (-x) ≤ 1 := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hs : (S:ℝ) ≤ Real.exp x := by
    rw [S,Int.cast_pow,Int.cast_ofNat]
    apply (pow_le_pow_left₀ (by norm_num) he 896).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    exact hx
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos x)]
  exact hs


variable {x u : ℝ} {a : Box}

lemma horner_ok (ha : a.Ok u) (hu : 0 ≤ u) (hl : u ≤ 1) (k n : ℕ) :
    (horner a k n).Ok (H u k n) := by
  have ho : (nat 1).Ok 1 := by simpa using nat_ok 1
  induction n generalizing k with
  | zero => exact ho
  | succ n ih =>
    exact ho.sub ((ha.mulNN (ih (k+1)) hu (H_range hu hl _ _).1).divN (k+1) (Nat.succ_pos _))

lemma initial_ok (ha : a.Ok u) (hu : 0 ≤ u) (hl : u ≤ 1/2^16) :
    (Box.mk ((horner a 0 55).lo - 2) ((horner a 0 55).hi + 2)).Ok (exp (-u)) := by
  obtain ⟨h₁,h₂⟩ := horner_ok ha hu (by linarith) 0 55
  have he := (le_div_iff₀ Spos).mp (H_error hu hl)
  have he' : |S * (exp (-u)-H u 0 55)| ≤ 2 := by
    rw [abs_mul,abs_of_pos Spos,mul_comm]
    exact he
  obtain ⟨he₁,he₂⟩ := abs_le.mp he'
  simp only [Box.Ok,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [he₁,he₂,h₁,h₂]

lemma squares_ok (ha : a.Ok (exp (-u))) (n : ℕ) :
    (squares a n).Ok (exp (-(u * (2:ℝ)^n))) := by
  induction n with
  | zero => simpa only [squares,pow_zero,mul_one] using ha
  | succ n ih =>
    rw [squares,pow_succ,← mul_assoc,mul_two,neg_add,exp_add]
    exact ih.mulNN ih (exp_pos _).le (exp_pos _).le

theorem expNeg_ok (ha : a.Ok x) (hx : 0 ≤ x) : (expNeg a).Ok (exp (-x)) := by
  have he := mul_nonneg Spos.le (exp_pos (-x)).le
  rw [expNeg]
  split
  · rename_i h
    have hh : 896*(S:ℝ) ≤ a.lo := by exact_mod_cast h
    have hx' : 896 ≤ x := le_of_mul_le_mul_right (hh.trans (by rw [mul_comm x]; exact ha.1)) Spos
    simp only [Box.Ok,Int.cast_zero,Int.cast_one]
    exact ⟨he,exp_small hx'⟩
  split
  · rename_i h
    have hh : (a.hi:ℝ) ≤ 4096*S := by exact_mod_cast h
    have hx' : x ≤ 4096 := le_of_mul_le_mul_right
      ((show x*(S:ℝ) ≤ a.hi by rw [mul_comm]; exact ha.2).trans hh) Spos
    have hb := ha.divN (2^28) (by positivity)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hb
    have hd : x / (2:ℝ)^28 ≤ 1/2^16 := by linarith
    have hi := squares_ok (initial_ok hb (by positivity) hd) 28
    rw [div_mul_cancel₀ _ (by positivity)] at hi
    exact hi
  simp only [Box.Ok,Int.cast_zero]
  exact ⟨he,mul_le_of_le_one_right Spos.le (exp_le_one_iff.mpr (by linarith))⟩

end Whole.Grid.Fixed
end
end PartFixTransExp

/-! ## FixTransLog -/
section PartFixTransLog
/-! The remaining logarithm series is at most four times the next
odd power. This supports early termination for small arguments. -/
noncomputable section
open Real
namespace Whole.Grid.Fixed

def logTerm (z : ℝ) (k : ℕ) := (2:ℝ) * (1 / (2*k+1)) * z^(2*k+1)
def logRest (z : ℝ) (k : ℕ) := ∑' i : ℕ, logTerm z (i+k)

variable {z x : ℝ} {v p a : Box}

lemma logSum (hz : 0 ≤ z) (hl : z ≤ 1/2) :
    HasSum (logTerm z) (log (1+z) - log (1-z)) :=
  Real.hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_nonneg hz]; linarith)

lemma logRest_sum (hz : 0 ≤ z) (hl : z ≤ 1/2) (k : ℕ) :
    HasSum (fun i : ℕ => logTerm z (i+k)) (logRest z k) :=
  ((summable_nat_add_iff k).mpr (logSum hz hl).summable).hasSum

lemma logRest_succ (hz : 0 ≤ z) (hl : z ≤ 1/2) (k : ℕ) :
    logRest z k = 2*z^(2*k+1) / (2*k+1:ℕ) + logRest z (k+1) := by
  have h := (logRest_sum hz hl k).summable.tsum_eq_zero_add
  simp only [Nat.zero_add,show ∀ i : ℕ, i+1+k=i+(k+1) by intro; omega] at h
  unfold logRest
  rw [h]
  congr 1
  unfold logTerm
  push_cast
  ring

lemma logRest_bound (hz : 0 ≤ z) (hl : z ≤ 1/2) (k : ℕ) :
    0 ≤ logRest z k ∧ logRest z k ≤ 4*z^(2*k+1) := by
  have hs := logRest_sum hz hl k
  refine ⟨hs.nonneg (fun i => by unfold logTerm; positivity),?_⟩
  have ht := (hasSum_geometric_of_lt_one (sq_nonneg z)
    (show z^2 < 1 by nlinarith)).mul_left (2*z^(2*k+1))
  have hbo (i : ℕ) : logTerm z (i+k) ≤ 2*z^(2*k+1)*(z^2)^i := by
    unfold logTerm
    rw [show 2*(i+k)+1=2*k+1+2*i by omega,pow_add,pow_mul]
    have hc : (1:ℝ)/(2*(↑(i+k:ℕ))+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp; positivity)
    calc
      _ ≤ 2*1*(z^(2*k+1)*(z^2)^i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
      _ = _ := by ring
  refine (hasSum_le hbo hs ht).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by nlinarith : 0 < 1-z^2)]
  rw [mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1/2 ≤ 1-z^2)
    (by positivity : 0 ≤ z^(2*k+1))]

lemma logEnd_ok (hz : 0 ≤ z) (hl : z ≤ 1/2) (k : ℕ)
    (hp : p.Ok (z^(2*k+1))) : (Box.mk 0 (4*p.hi)).Ok (logRest z k) := by
  obtain ⟨h₁,h₂⟩ := logRest_bound hz hl k
  simp only [Box.Ok,Int.cast_zero,Int.cast_mul,Int.cast_ofNat]
  exact ⟨mul_nonneg Spos.le h₁, by linarith [mul_le_mul_of_nonneg_left h₂ Spos.le,hp.2]⟩

lemma logSeries_ok (hz : 0 ≤ z) (hl : z ≤ 1/2) (hv : v.Ok (z*z))
    (k n : ℕ) (hp : p.Ok (z^(2*k+1))) :
    (logSeries v p k n).Ok (logRest z k) := by
  induction n generalizing p k with
  | zero => exact logEnd_ok hz hl k hp
  | succ n ih =>
    rw [logSeries]
    split
    · exact logEnd_ok hz hl k hp
    rw [logRest_succ hz hl]
    have h := (hp.smul 2).divN (2*k+1) (by omega)
    rw [Nat.cast_ofNat,mul_comm _ (2:ℝ)] at h
    apply h.add
    apply ih
    rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add,sq]
    exact hp.mulNN hv (by positivity) (by positivity)

lemma logUnit_ok (ha : a.Ok x) (hl : S ≤ a.lo) (hu : x ≤ 3) :
    (logUnit a).Ok (log x) := by
  have hx : 1 ≤ x := le_of_mul_le_mul_left
    ((show (S:ℝ)*1 ≤ a.lo by rw [mul_one]; exact_mod_cast hl).trans ha.1) Spos
  let z := (x-1)/(x+1)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have ht : z ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < x+1)).mpr (by linarith)
  have hn : (nat 1).Ok 1 := by simpa using nat_ok 1
  have hd : 0 < (a.add (nat 1)).lo := by
    simp only [Box.add,nat,int,Nat.cast_one,mul_one]
    linarith [S_pos]
  have hb := (ha.sub hn).divNN (ha.add hn) (sub_nonneg.mpr hx) hd
  have hlog : logRest z 0 = log x := by
    have he : (1+z)/(1-z) = x := by
      rw [div_eq_iff (by linarith : 1-z ≠ 0)]
      unfold z
      have hp : 0 < x+1 := by linarith
      field_simp
      ring
    have hm := (logSum hz ht).tsum_eq
    unfold logRest
    simp only [Nat.add_zero]
    rw [hm,← log_div (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0),he]
  rw [← hlog]
  exact logSeries_ok hz ht (hb.mulNN hb hz hz) 0 256 (by simpa [z] using hb)

lemma logTwo_ok : logTwo.Ok (log 2) := by
  refine logUnit_ok (by simpa using nat_ok 2) ?_ (by norm_num)
  simp only [nat,int,Nat.cast_ofNat]
  linarith [S_pos]

lemma logRaw_ok (ha : a.Ok x) (hp : 0 < a.lo) : (logRaw a).Ok (log x) := by
  have hn : (nat 1).Ok 1 := by simpa using nat_ok 1
  have h := hn.sub (hn.divNN ha (by norm_num) hp)
  rw [one_div] at h
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (ha.pos hp)) Spos.le),
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (ha.pos hp)) Spos.le).trans (ha.sub hn).2⟩

lemma logNorm_ok (ha : a.Ok x) (hp : 0 < a.lo) : (logNorm a).Ok (log x) := by
  rw [logNorm]
  split
  · rename_i h
    have hh : (a.hi:ℝ) ≤ 3*S := by exact_mod_cast h.2
    exact logUnit_ok ha h.1 (le_of_mul_le_mul_left ((ha.2.trans hh).trans_eq (mul_comm ..)) Spos)
  exact logRaw_ok ha hp

lemma lower_pos {q : ℤ} (hp : 0 < q) :
    0 < q / ((2:ℕ)^(q.toNat.log2-896) : ℕ) := by
  have hm : 2^(q.toNat.log2-896) ≤ q.toNat :=
    (Nat.le_log2 (by omega : q.toNat ≠ 0)).mp (Nat.sub_le _ _)
  have hl : (((2:ℕ)^(q.toNat.log2-896) : ℕ):ℤ) ≤ q := by omega
  exact lt_of_lt_of_le (by decide : (0:ℤ) < 1)
    ((Int.le_ediv_iff_mul_le (by positivity)).mpr (by rwa [one_mul]))

theorem logBox_ok (ha : a.Ok x) (hp : 0 < a.lo) : (logBox a).Ok (log x) := by
  have hx := ha.pos hp
  unfold logBox
  dsimp only
  split
  · let k := 896 - a.lo.toNat.log2
    have h := (logNorm_ok (ha.smul (2^k))
      (by unfold Box.smul; exact mul_pos hp (by positivity))).sub (logTwo_ok.smul k)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_mul hx.ne' (by positivity),log_pow,
      mul_comm (log 2),add_sub_cancel_right] at h
    exact h
  let k := a.lo.toNat.log2 - 896
  have h := (logNorm_ok (ha.divN (2^k) (by positivity)) (lower_pos hp)).add (logTwo_ok.smul k)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_div hx.ne' (by positivity),log_pow,
    mul_comm (log 2),sub_add_cancel] at h
  exact h

end Whole.Grid.Fixed
end
end PartFixTransLog

/-! ## FixTrans -/
section PartFixTrans
/-! Certified outward rounding of exp(-x) and log(x) at scale 2^896. -/
end PartFixTrans

/-! ## FixWeight -/
section PartFixWeight
namespace Whole.Grid.Fixed
open Real
variable {i : ℤ} {t : Box}

lemma time_ok (he : tBox i = some t) : t.Ok (time i) := by
  unfold tBox at he
  split at he
  · rename_i hi
    have hh : (i:ℝ) ≤ 0 := by exact_mod_cast hi
    obtain rfl := Option.some.inj he
    have h := (int_ok (-i)).divN 14 (by decide)
    push_cast at h
    have hs := expNeg_ok h (by linarith)
    rwa [neg_div,neg_neg] at hs
  rename_i hi
  have hh : 0 < (i:ℝ) := by exact_mod_cast lt_of_not_ge hi
  let b := expNeg ((int i).divN 14)
  have h := (int_ok i).divN 14 (by decide)
  push_cast at h
  have hb : b.Ok (exp (-(i/14))) := expNeg_ok h (by positivity)
  change (if 0 < b.lo then some ((nat 1).divNN b) else none) = _ at he
  split at he
  · rename_i hp
    obtain rfl := Option.some.inj he
    have hx := (nat_ok 1).divNN hb (by norm_num) hp
    simpa [Real.exp_neg,one_div,time] using hx
  contradiction

lemma weight_ok (ht : t.Ok (time i)) (k : ℕ) :
    (weightBox t k).Ok (elem ((height k:ℝ)/100) i) := by
  have h := pos_time i
  have ha := (ht.smul (height k)).divN 100 (by decide)
  have hb := ht.divN 14 (by decide)
  push_cast at ha hb
  rw [show time i*(height k:ℝ)/100 = (height k:ℝ)/100*time i by ring] at ha
  exact hb.mulNN (expNeg_ok ha (by positivity)) (by positivity) (Real.exp_pos _).le

lemma prime_ok (ht : t.Ok (time i)) (p : ℕ) (hp : p.Prime) (hl : p < 7) :
    (rankGet (primeArray t) p).Ok ((p:ℝ)^(-(1+time i))) := by
  have he : (rankGet primeLogs p).Ok (log p) := by
    rw [primeLogs,fetch _ _ hl]
    simp only [hp.ne_zero,if_false]
    exact logBox_ok (nat_ok p) (by
      change (0:ℤ) < S * p
      exact mul_pos S_pos (by exact_mod_cast hp.pos))
  have hv : ((nat 1).add t).Ok (1+time i) := by simpa using (nat_ok 1).add ht
  have ht' := pos_time i
  have hx := he.mulNN hv (Real.log_natCast_nonneg _) (by positivity)
  rw [primeArray,fetch _ _ hl,Real.rpow_def_of_pos (by exact_mod_cast hp.pos : (0:ℝ)<p),mul_neg]
  exact expNeg_ok hx (mul_nonneg (Real.log_natCast_nonneg _) (by positivity))

end Whole.Grid.Fixed
end PartFixWeight

/-! ## FixRankSeries -/
section PartFixRankSeries
/-! The product in the convolution retains both factors of the fixed scale.
It is divided only once per rank, together with the rank denominator. -/
namespace Whole.Grid.Fixed
open Finset

theorem rankSum_ok {f : ℕ → Box} {v : ℕ → ℝ} {n : ℕ}
    (h : ∀ k : ℕ, k < n → (f k).Ok (v k)) :
    (rankSum f n).Ok (∑ k ∈ range n, v k) := by
  induction n with
  | zero => simpa [rankSum] using nat_ok 0
  | succ n ih =>
    rw [rankSum,sum_range_succ]
    exact (ih (fun k hk => h k (by omega))).add (h n (by omega))

theorem rankSum_Icc_ok {f : ℕ → Box} {v : ℕ → ℝ} {n : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ n → (f (k-1)).Ok (v k)) :
    (rankSum f n).Ok (∑ k ∈ Icc 1 n, v k) := by
  induction n with
  | zero => simpa [rankSum] using nat_ok 0
  | succ n ih =>
    rw [rankSum,sum_Icc_succ_top (by omega)]
    exact (ih (fun k hk hh => h k hk (by omega))).add (h (n+1) (by omega) le_rfl)

theorem rankBuild_size (b : Box) (step : Array Box → ℕ → Box) (n : ℕ) :
    (rankBuild b step n).size = n+1 := by
  induction n with
  | zero => simp [rankBuild]
  | succ n ih => simp [rankBuild,ih]

theorem rankBuild_ok {b : Box} {step : Array Box → ℕ → Box}
    {v : ℕ → ℝ} {N : ℕ} (h₀ : b.Ok (v 0))
    (hs : ∀ (a : Array Box) (n : ℕ), n < N →
      (∀ k : ℕ, k ≤ n → (rankGet a k).Ok (v k)) → (step a n).Ok (v (n+1)))
    (k : ℕ) (hk : k ≤ N) :
    (rankGet (rankBuild b step N) k).Ok (v k) := by
  induction N generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simpa [rankGet,rankBuild] using h₀
  | succ n ih =>
    have ih' := ih (fun a j hj => hs a j (by omega))
    unfold rankGet
    rw [rankBuild,Array.getElem?_push,rankBuild_size]
    rcases hk.eq_or_lt with rfl | h
    · rw [if_pos rfl]
      exact hs _ n (by omega) ih'
    · rw [if_neg h.ne]
      exact ih' _ (Nat.le_of_lt_succ h)

theorem rankPrime_ok {b : Box} {x : ℝ} (hb : b.Ok x) (hx : 0 ≤ x)
    (k : ℕ) (h : k ≤ 128) : (rankGet (rankPrime b) k).Ok (x^k) := by
  refine rankBuild_ok (v:=fun k => x^k) (by simpa using nat_ok 1) ?_ k h
  intro a n _ hi
  change ((rankGet a n).mulNN b).Ok (x^(n+1))
  rw [pow_succ]
  exact (hi n le_rfl).mulNN hb (pow_nonneg hx n) hx

theorem rankProduct_ok {a b : Box} {x y : ℝ} (ha : a.Ok x) (hb : b.Ok y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (rankProduct a b).Ok (S*(x*y)) := by
  have h₁ : (↑(max 0 a.lo):ℝ) ≤ S*x := by
    rw [Int.cast_max,Int.cast_zero]
    exact max_le (mul_nonneg Spos.le hx) ha.1
  have h₂ : (↑(max 0 b.lo):ℝ) ≤ S*y := by
    rw [Int.cast_max,Int.cast_zero]
    exact max_le (mul_nonneg Spos.le hy) hb.1
  unfold Box.Ok rankProduct
  simp only [Int.cast_mul]
  rw [show (S:ℝ)*(S*(x*y)) = (S*x)*(S*y) by ring]
  exact ⟨mul_le_mul h₁ h₂ (by exact_mod_cast (le_max_left 0 b.lo)) (mul_nonneg Spos.le hx),
    mul_le_mul ha.2 hb.2 (mul_nonneg Spos.le hy) ((mul_nonneg Spos.le hx).trans ha.2)⟩

theorem rankSeries_ok {q : Array Box} {v : ℕ → ℝ}
    (hv : ∀ j : ℕ, 0 ≤ v j)
    (hq : ∀ j : ℕ, j < 128 → (rankGet q j).Ok (v j))
    (j : ℕ) (hj : j ≤ 128) :
    (rankGet (rankSeries q) j).Ok (series v j) := by
  have hnn (k : ℕ) : 0 ≤ series v k :=
    (series_bounds (p:=v) (q:=v) k (fun a _ => hv a) (fun _ _ => le_rfl)).1
  refine rankBuild_ok (v:=series v) (by simpa [series] using nat_ok 1) ?_ j hj
  intro a n hn hi
  have h := rankSum_ok (n:=n+1)
    (f:=fun k => rankProduct (rankGet q k) (rankGet a (n-k)))
    (v:=fun k => (S:ℝ)*(v k * series v (n-k))) fun k hk =>
      rankProduct_ok (hq k (by omega)) (hi (n-k) (by omega)) (hv k) (hnn (n-k))
  have hs : 0 < S.toNat := by have := S_pos; omega
  have he : (S.toNat:ℝ) = S := by exact_mod_cast Int.toNat_of_nonneg S_pos.le
  have hd := h.divN (S.toNat * (n+1)) (Nat.mul_pos hs (Nat.succ_pos _))
  rw [← Finset.mul_sum,Nat.cast_mul,he,mul_div_mul_left _ _ Spos.ne'] at hd
  rw [series]
  exact hd

end Whole.Grid.Fixed
end PartFixRankSeries

/-! ## FixRankMu -/
section PartFixRankMu
namespace Whole.Grid.Fixed

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem rank_mu_table :
    (List.range 225).all (fun j => decide (muRank j = ArithmeticFunction.moebius j)) = true := by
  decide +kernel

theorem muRank_eq {j : ℕ} (h : j ≤ 224) : muRank j = ArithmeticFunction.moebius j :=
  of_decide_eq_true (List.all_eq_true.mp rank_mu_table j (List.mem_range.mpr (by omega)))

end Whole.Grid.Fixed
end PartFixRankMu

/-! ## FixRank -/
section PartFixRank
/-! Kernel proof that the three prime cutoffs use enclosures for both
clipped endpoint series of the finite elementary test. -/
namespace Whole.Grid.Fixed
open Finset Small

variable {i : ℤ} {m : ℕ} {l r : Array Box}

private theorem rank_signed {b : Box} {v e t : ℝ} (z : ℤ)
    (hv : b.Ok (v-e) ∧ b.Ok (v+e)) (ht : t = -1 ∨ t = 1) :
    (b.scale z).Ok ((z:ℝ)*v + t*(|(z:ℝ)| * e)) := by
  rcases le_total 0 (z:ℝ) with h | h
  · rw [abs_of_nonneg h]
    rcases ht with rfl | rfl
    · convert hv.1.scale z using 1
      ring
    · convert hv.2.scale z using 1
      ring
  · rw [abs_of_nonpos h]
    rcases ht with rfl | rfl
    · convert hv.2.scale z using 1
      ring
    · convert hv.1.scale z using 1
      ring

theorem rankMob_ok {k : ℕ} (hk : 1 ≤ k)
    (hl : ∀ d : ℕ, 1 ≤ d → d ≤ 224 →
      (l[d]?.getD (nat 0)).Ok (base i d - spread i d) ∧
      (l[d]?.getD (nat 0)).Ok (base i d + spread i d))
    {t : ℝ} (ht : t = -1 ∨ t = 1) :
    (rankMob l k).Ok (mobEval k (base i) + t * mobWidth k (spread i)) := by
  rw [mobEval,mobWidth,Finset.mul_sum,← sum_add_distrib]
  apply rankSum_Icc_ok
  intro d hd hd'
  have hdk : d*k ≤ 224 :=
    (Nat.mul_le_mul_right k hd').trans (Nat.div_mul_le_self 224 k)
  have hd224 : d ≤ 224 := (Nat.le_mul_of_pos_right d hk).trans hdk
  rw [Nat.sub_add_cancel hd,← muRank_eq hd224]
  by_cases hm : muRank d = 0
  · simpa [hm] using nat_ok 0
  rw [if_neg hm,← mul_div_assoc,← add_div]
  exact (rank_signed (muRank d) (hl (d*k) (Nat.mul_pos hd hk) hdk) ht).divN d hd

theorem rankRadius_ok {t : ℝ} (ht : t = -1 ∨ t = 1) :
    rankRadius.Ok (t * (3/2^224)) := by
  have hv := (nat_ok 3).divN (2^224) (by positivity)
  push_cast at hv
  have hh := hv.2
  have hn : (0:ℝ) ≤ S * (3/2^224) := mul_nonneg Spos.le (by positivity)
  rcases ht with rfl | rfl <;>
    simp only [rankRadius,Box.Ok,Int.cast_neg,neg_one_mul,one_mul] <;>
    constructor <;> linarith only [hh,hn]

private theorem exclude3 (s : ℝ) : excluded 3 s = (2:ℝ)^(-s) := by
  norm_num [excluded,sum_range_succ,Nat.not_prime_zero,Nat.not_prime_one,show Nat.Prime 2 by decide]

private theorem exclude5 (s : ℝ) : excluded 5 s = (2:ℝ)^(-s) + (3:ℝ)^(-s) := by
  norm_num [excluded,sum_range_succ,Nat.not_prime_zero,Nat.not_prime_one,show Nat.Prime 2 by decide,
    show Nat.Prime 3 by decide,show ¬Nat.Prime 4 by decide]

private theorem exclude7 (s : ℝ) : excluded 7 s =
    (2:ℝ)^(-s) + (3:ℝ)^(-s) + (5:ℝ)^(-s) := by
  norm_num [excluded,sum_range_succ,Nat.not_prime_zero,Nat.not_prime_one,show Nat.Prime 2 by decide,
    show Nat.Prime 3 by decide,show ¬Nat.Prime 4 by decide,
    show Nat.Prime 5 by decide,show ¬Nat.Prime 6 by decide]

private theorem prime_aux (p : ℕ) {k : ℕ} (hk : k ≤ 128)
    (hr : (r[p]?.getD (nat 0)).Ok ((p:ℝ)^(-(1+time i)))) :
    (rankGet (rankPrime (rankGet r p)) k).Ok ((p:ℝ)^(-frequency i k)) := by
  rw [frequency,show -((k:ℝ)*(1+time i)) = -(1+time i)*k by ring,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact rankPrime_ok hr (Real.rpow_nonneg (Nat.cast_nonneg _) _) k hk

theorem rankDelete_ok (hm : Cutoff m) {k : ℕ} (hk : k ≤ 128)
    (hr : ∀ p : ℕ, p.Prime → p < 7 → (r[p]?.getD (nat 0)).Ok ((p:ℝ)^(-(1+time i)))) :
    (rankDelete m k (rankPrime (rankGet r 2))
      (if 3 < m then rankPrime (rankGet r 3) else #[])
      (if 5 < m then rankPrime (rankGet r 5) else #[])).Ok (excluded m (frequency i k)) := by
  have h₂ := prime_aux 2 hk (hr 2 (by decide) (by decide))
  have h₃ := prime_aux 3 hk (hr 3 (by decide) (by decide))
  have h₅ := prime_aux 5 hk (hr 5 (by decide) (by decide))
  push_cast at h₂ h₃ h₅
  rcases hm with rfl|rfl|rfl
  · rw [exclude3]
    exact h₂
  · rw [exclude5]
    exact h₂.add h₃
  · rw [exclude7]
    exact (h₂.add h₃).add h₅

theorem rankPowers_ok (hm : Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l[k]?.getD (nat 0)).Ok (base i k - spread i k) ∧
      (l[k]?.getD (nat 0)).Ok (base i k + spread i k))
    (hr : ∀ p : ℕ, p.Prime → p < 7 → (r[p]?.getD (nat 0)).Ok ((p:ℝ)^(-(1+time i))))
    {t : ℝ} (ht : t = -1 ∨ t = 1) {a : ℕ} (ha : a < 128) :
    (rankGet (rankPowers m l r) a).Ok
      (max 0 (approxPower m i a + t * mobRadius (a+1) (spread i))) := by
  have h := ((rankMob_ok (Nat.succ_pos a) hl ht).sub
    (rankDelete_ok hm (k:=a+1) ha hr)).add (rankRadius_ok ht)
  simp only [rankGet,rankPowers,Array.getElem?_ofFn,dif_pos ha,Option.getD_some]
  apply Box.Ok.clip
  convert h using 1
  unfold approxPower mobRadius
  ring

theorem ranks_ok (hm : Cutoff m)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 224 →
      (l[k]?.getD (nat 0)).Ok (base i k - spread i k) ∧
      (l[k]?.getD (nat 0)).Ok (base i k + spread i k))
    (hr : ∀ p : ℕ, p.Prime → p < 7 → (r[p]?.getD (nat 0)).Ok ((p:ℝ)^(-(1+time i))))
    (j : ℕ) (hj : j ≤ 128) :
    ((ranks m l r)[j]?.getD (nat 0)).Ok (series (lowerPower m i) j) ∧
    ((ranks m l r)[j]?.getD (nat 0)).Ok (series (upperPower m i) j) := by
  constructor
  · refine rankSeries_ok (q:=rankPowers m l r) (v:=lowerPower m i)
      (fun _ => le_max_left ..) ?_ j hj
    intro a ha
    simpa only [neg_one_mul,lowerPower,sub_eq_add_neg]
      using rankPowers_ok hm hl hr (t:= -1) (Or.inl rfl) ha
  · refine rankSeries_ok (q:=rankPowers m l r) (v:=upperPower m i)
      (fun _ => le_max_left ..) ?_ j hj
    intro a ha
    simpa only [one_mul,upperPower]
      using rankPowers_ok hm hl hr (t:=1) (Or.inr rfl) ha

end Whole.Grid.Fixed
end PartFixRank

/-! ## FixZetaRows -/
section PartFixZetaRows
/-! Correctness of the signed row accumulation. All frequencies
retain the full integer scale until division by the common denominator. -/
noncomputable section
open Real Finset
namespace Whole.Grid.Fixed.Zeta

lemma binoms_value {n : ℕ} (hn : n < 400) :
    binoms[n]?.getD 0 = (Nat.choose 400 n:ℤ) := by
  rw [binoms,Array.getElem?_ofFn,dif_pos hn,Nat.choose_eq_fast_choose]
  rfl

lemma prefix_value (n : ℕ) (hn : n ≤ 400) :
    zPrefix n = ∑ k ∈ range n, (Nat.choose 400 k:ℤ) := by
  induction n with
  | zero => simp [zPrefix]
  | succ n ih =>
    rw [zPrefix,sum_range_succ,ih (by omega),binoms_value (by omega)]

lemma coeff_value {n : ℕ} (hn : n < 400) :
    coefficients[n]?.getD 0 = etaNumerator 400 n := by
  rw [coefficients,Array.getElem?_ofFn,dif_pos hn,Option.getD_some,etaNumerator,
    prefix_value (n+1) hn]

lemma inflate_ok {a : Box} {x : ℝ} (ha : a.Ok x) {e : ℤ} (he : 0 ≤ e) :
    (inflate a e).Ok x := by
  have he' : (0:ℝ) ≤ e := by exact_mod_cast he
  simp only [Box.Ok,inflate,Int.cast_sub,Int.cast_add]
  exact ⟨(sub_le_self _ he').trans ha.1,ha.2.trans (le_add_of_nonneg_right he')⟩

lemma inflate_add (a b : Box) (u v : ℤ) :
    inflate (a.add b) (u+v) = (inflate a u).add (inflate b v) := by
  simp only [inflate,Box.add]
  congr 1 <;> ring

lemma allowance_nn : 0 ≤ allowance := by unfold allowance tiny; positivity

lemma drop {p : Box} {x : ℝ} {k j : ℕ} (hp : p.Ok (x^k)) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ht : p.hi ≤ tiny) (hj : k ≤ j) {c : ℤ} (hc : |c| ≤ 2^400) :
    (inflate (nat 0) allowance).Ok (x^j * c) := by
  have hb := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1 hx.2 hj) Spos.le).trans
    (hp.2.trans (show (p.hi:ℝ) ≤ tiny by exact_mod_cast ht))
  have hc' : |(c:ℝ)| ≤ ((2:ℤ)^400:ℤ) := by exact_mod_cast hc
  have hh : |(S:ℝ)*(x^j * c)| ≤ allowance := by
    rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg Spos.le (pow_nonneg hx.1 _)),
      allowance,Int.cast_mul]
    exact mul_le_mul hb hc' (abs_nonneg _) ((mul_nonneg Spos.le (pow_nonneg hx.1 _)).trans hb)
  simpa only [Box.Ok,inflate,nat,int,Nat.cast_zero,mul_zero,zero_sub,zero_add,
    Int.cast_neg] using abs_le.mp hh

lemma scatter_size (a : Box) (c : ℤ) (k : ℕ) (p : Box) (l : Array Box) (f : ℕ) :
    (scatter a c k p l f).size = l.size := by
  induction f generalizing k p l with
  | zero => rw [scatter]
  | succ f ih =>
    rw [scatter]
    split
    · rfl
    · rw [ih,Array.size_setIfInBounds]

lemma scatter_below (a : Box) (c : ℤ) (k : ℕ) (p : Box) (l : Array Box) (f j : ℕ) (hj : j < k) :
    lookup (scatter a c k p l f) j = lookup l j := by
  induction f generalizing k p l with
  | zero => rw [scatter]
  | succ f ih =>
    rw [scatter]
    split
    · rfl
    · rw [ih _ _ _ (by omega),lookup,Array.getElem?_setIfInBounds_ne hj.ne']
      rfl

lemma scatter_entry {a : Box} {c : ℤ} {x : ℝ}
    (ha : a.Ok x) (hx : x ∈ Set.Icc (0:ℝ) 1) (hc : |c| ≤ 2^400)
    (k : ℕ) (p : Box) (l : Array Box) (f j : ℕ) (hp : p.Ok (x^k))
    (hj : k ≤ j) (hf : j < k+f) (hl : j < l.size) :
    ∃ b : Box, lookup (scatter a c k p l f) j = (lookup l j).add b ∧
      (inflate b allowance).Ok (x^j * c) := by
  induction f generalizing k p l with
  | zero => omega
  | succ f ih =>
    rw [scatter]
    split
    next ht =>
      exact ⟨nat 0,by simp [Box.add,nat,int],drop hp hx ht hj hc⟩
    rcases hj.eq_or_lt with rfl|hj'
    · rw [scatter_below _ _ _ _ _ _ _ (by omega)]
      refine ⟨p.scale c,?_,inflate_ok (hp.scale c) allowance_nn⟩
      rw [lookup,Array.getElem?_setIfInBounds_self,if_pos hl]
      rfl
    have hp' : (p.mulNN a).Ok (x^(k+1)) := by
      rw [pow_succ]
      exact hp.mulNN ha (pow_nonneg hx.1 _) hx.1
    obtain ⟨b,he,hb⟩ := ih (k+1) (p.mulNN a)
      (l.setIfInBounds k ((lookup l k).add (p.scale c))) hp' hj' (by omega)
      (by rw [Array.size_setIfInBounds]; exact hl)
    refine ⟨b,he.trans ?_,hb⟩
    simp only [lookup,Array.getElem?_setIfInBounds_ne hj'.ne]

lemma totals_size (v : Box) (n : ℕ) : (totals v n).size = 225 := by
  induction n with
  | zero => simp [totals]
  | succ n ih => rw [totals,scatter_size,ih]

def inner (s : ℝ) (k r : ℕ) :=
  ((r:ℝ)+1)^(-(k*s)) * etaNumerator 400 r

lemma totals_ok {v : Box} {s : ℝ} (hs : 0 ≤ s)
    (hr : ∀ r < 400, (root v r).Ok (((r:ℝ)+1)^(-s)))
    (n : ℕ) (hn : n ≤ 400) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 224) :
    (inflate (lookup (totals v n) k) (n*allowance)).Ok (∑ r ∈ range n, inner s k r) := by
  induction n with
  | zero =>
    simp [totals,lookup,show k < 225 by omega,inflate,Box.Ok,nat,int]
  | succ r ih =>
    have hr' : r < 400 := hn
    have ha := hr r hr'
    have hx : ((r:ℝ)+1)^(-s) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)⟩
    obtain ⟨b,he,hb⟩ := scatter_entry ha hx (etaNumerator_abs_le 400 r) 1
      (root v r) (totals v r) 224 k (by rwa [pow_one]) hk (by omega)
      (by rw [totals_size]; omega)
    have he' : inner s k r = (((r:ℝ)+1)^(-s))^k * etaNumerator 400 r := by
      rw [inner,← Real.rpow_mul_natCast (by positivity : 0 ≤ (r:ℝ)+1)]
      rw [show -((k:ℝ)*s) = -s*k by ring]
    rw [sum_range_succ,he',totals,coeff_value hr',he,Nat.cast_add,Nat.cast_one,add_mul,one_mul,inflate_add]
    exact (ih (by omega)).add hb

lemma numerator_ok {v : Box} {s : ℝ} (hs : 0 ≤ s)
    (hr : ∀ r < 400, (root v r).Ok (((r:ℝ)+1)^(-s)))
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 224) :
    ((inflate (lookup (totals v 400) k) (400*allowance)).divN (2^400)).Ok (etaSum (k*s) 400) := by
  have h := (totals_ok hs hr 400 le_rfl k hk hk').divN (2^400) (by positivity)
  rw [etaSum_int_formula]
  simpa only [inner,Nat.cast_ofNat,Nat.cast_pow] using h

end Whole.Grid.Fixed.Zeta
end
end PartFixZetaRows

/-! ## FixZetaPack -/
section PartFixZetaPack
/-! Successful completion implies that each frequency was checked
against its own denominator and logarithm domain. -/
noncomputable section
namespace Whole.Grid.Fixed.Zeta
variable {pole : Bool} {a : Array Box} {y : Box}

lemma pack_size {k : ℕ} {p : Box} {l : Array Box} {f : ℕ} {w : Array Box}
    (he : pack pole a y k p l f = some w) : w.size = l.size := by
  induction f generalizing k p l with
  | zero =>
    rw [pack,Option.some.injEq] at he
    rw [he]
  | succ f ih =>
    rw [pack] at he
    obtain ⟨v,_,hv⟩ := Option.bind_eq_some_iff.mp he
    exact (ih hv).trans Array.size_setIfInBounds

lemma pack_below {k : ℕ} {p : Box} {l : Array Box} {f : ℕ} {w : Array Box}
    (he : pack pole a y k p l f = some w) {j : ℕ} (hj : j < k) :
    lookup w j = lookup l j := by
  induction f generalizing k p l with
  | zero =>
    rw [pack,Option.some.injEq] at he
    rw [he]
  | succ f ih =>
    rw [pack] at he
    obtain ⟨v,_,hv⟩ := Option.bind_eq_some_iff.mp he
    rw [ih hv (by omega),lookup,Array.getElem?_setIfInBounds_ne hj.ne']
    rfl

lemma pack_entry {x : ℝ} (hy : y.Ok x) (hx : 0 ≤ x) {k : ℕ} {p : Box}
    {l : Array Box} {f : ℕ} {w : Array Box} (hp : p.Ok (x^k))
    (he : pack pole a y k p l f = some w)
    (j : ℕ) (hj : k ≤ j) (hf : j < k+f) (hl : j < l.size) :
    ∃ b : Box, b.Ok (x^j) ∧ entry pole a j b = some (lookup w j) := by
  induction f generalizing k p l with
  | zero => omega
  | succ f ih =>
    rw [pack] at he
    obtain ⟨v,hv,hrest⟩ := Option.bind_eq_some_iff.mp he
    rcases hj.eq_or_lt with rfl | hj'
    · refine ⟨p,hp,?_⟩
      rw [pack_below hrest (by omega),lookup,Array.getElem?_setIfInBounds_self,if_pos hl]
      exact hv
    have hp' : (p.mulNN y).Ok (x^(k+1)) := by
      rw [pow_succ]
      exact hp.mulNN hy (pow_nonneg hx _) hx
    exact ih hp' hrest hj' (by omega) (by rw [Array.size_setIfInBounds]; exact hl)

lemma table_size {v : Box} {l : Array Box} (he : table v pole = some l) : l.size = 225 := by
  rw [table] at he
  exact (pack_size he).trans Array.size_replicate

end Whole.Grid.Fixed.Zeta
end
end PartFixZetaPack

/-! ## FixZetaFinish -/
section PartFixZetaFinish
/-! The denominator uses the full-precision base 2^(-s) independently
of the small powers omitted from the numerator. Both numerator endpoints
are included in one interval before the logarithm is taken. -/
noncomputable section
open Real
namespace Whole.Grid.Fixed.Zeta
variable {v a p r z : Box} {s x y d : ℝ}

lemma root_ok (hv : v.Ok s) (hs : 0 ≤ s) (n : ℕ) (hn : n < 400) :
    (root v n).Ok (((n:ℝ)+1)^(-s)) := by
  have h0 : 0 < (nat (n+1)).lo := by
    simp only [nat,int]
    exact Int.mul_pos S_pos (by positivity)
  have h := logBox_ok (nat_ok (n+1)) h0
  rw [Nat.cast_add,Nat.cast_one] at h
  have hl := Real.log_nonneg (by simp : 1 ≤ (n:ℝ)+1)
  have he := expNeg_ok (h.mulNN hv hl hs) (mul_nonneg hl hs)
  rw [root,lookup,factors,Array.getElem?_ofFn,dif_pos hn,Option.getD_some,
    Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)+1),mul_neg]
  exact he

lemma both_num (ha : ((inflate a (400*allowance)).divN (2^400)).Ok x) :
    let b := ((inflate a (400*allowance)).divN (2^400)).add (cover ((nat 1).divN (2^400)))
    b.Ok x ∧ b.Ok (x+1/(2:ℝ)^400) := by
  have he : ((nat 1).divN (2^400)).Ok (1/(2:ℝ)^400) := by
    have h := (nat_ok 1).divN (2^400) (by positivity)
    rw [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  have h0 : (0:ℝ) ≤ S*(1/(2:ℝ)^400) := mul_nonneg Spos.le (by positivity)
  have hl : (cover ((nat 1).divN (2^400))).Ok 0 :=
    ⟨by simp only [cover,Int.cast_zero,mul_zero,le_refl],by rw [mul_zero]; exact h0.trans he.2⟩
  have hu : (cover ((nat 1).divN (2^400))).Ok (1/(2:ℝ)^400) :=
    ⟨by simpa only [cover,Int.cast_zero] using h0,he.2⟩
  exact ⟨by simpa only [add_zero] using ha.add hl,ha.add hu⟩

lemma widen_log (hx : z.Ok x) (hy : z.Ok y) (hr : r.Ok d) (hd : 0 ≤ d) :
    let l := inflate z (z.hi-z.lo+r.hi)
    l.Ok (x-(d+(y-x))) ∧ l.Ok (x+(d+(y-x))) := by
  have hd' := mul_nonneg Spos.le hd
  simp only [inflate,Box.Ok,Int.cast_add,Int.cast_sub]
  constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hr.2,hd']

lemma finish_ok (hs : 1 < s)
    (ha : ((inflate a (400*allowance)).divN (2^400)).Ok (etaSum s 400))
    (hp : p.Ok ((2:ℝ)^(-s))) (hr : r.Ok d) (hd : 0 ≤ d)
    (he : finish a p r = some z) :
    z.Ok (lowerLog s-(d+logGap s)) ∧ z.Ok (lowerLog s+(d+logGap s)) := by
  have hden : ((nat 1).sub (p.smul 2)).Ok (1-(2:ℝ)^(1-s)) := by
    rw [sub_eq_add_neg (1:ℝ) s,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,
      mul_comm (2:ℝ)]
    simpa only [Nat.cast_one,Nat.cast_ofNat] using (nat_ok 1).sub (hp.smul 2)
  have he0 := (etaSum_pos hs (show 0<400 by decide)).le
  obtain ⟨hl,hu⟩ := both_num ha
  rw [finish] at he
  dsimp only at he
  split at he
  next hden0 =>
    have hq := hl.divNN hden he0 hden0
    have hq' := hu.divNN hden (add_nonneg he0 (by positivity)) hden0
    split at he
    next hpos =>
      rw [Option.some.injEq] at he
      rw [← he,lowerLog,logGap,lowerLog]
      exact widen_log (logBox_ok hq hpos) (logBox_ok hq' hpos) hr hd
    contradiction
  contradiction

def bump (pole : Bool) (k : ℕ) : ℝ := if pole then 3*k*Real.exp (-120) else 0

lemma extra_ok (pole : Bool) (k : ℕ) : (extra pole k).Ok (bump pole k) ∧ 0 ≤ bump pole k := by
  cases pole with
  | false => exact ⟨by simpa [extra,bump] using nat_ok 0, le_rfl⟩
  | true =>
    have he := expNeg_ok (nat_ok 120) (by positivity)
    simp only [Nat.cast_ofNat] at he
    refine ⟨?_,by unfold bump; simp only [if_true]; positivity⟩
    have h := he.smul (3*k)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (Real.exp (-120))] at h
    simp only [extra,bump,if_true,poleError]
    exact h

lemma table_ok {pole : Bool} {l : Array Box}
    (hv : v.Ok s) (hs : 0 ≤ s) (he : table v pole = some l)
    (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 224) (hk : 1 < (k:ℝ)*s) (hskip : ¬ (pole ∧ k = 1)) :
    (lookup l k).Ok (lowerLog (k*s) - (bump pole k + logGap (k*s))) ∧
    (lookup l k).Ok (lowerLog (k*s) + (bump pole k + logGap (k*s))) := by
  have hy : (root v 1).Ok ((2:ℝ)^(-s)) := by
    simpa only [Nat.cast_one,one_add_one_eq_two] using root_ok hv hs 1 (by decide)
  rw [table] at he
  obtain ⟨b,hb,hf⟩ := pack_entry hy (by positivity) (k:=1) (by rwa [pow_one]) he k hl
    (by omega) (by rw [Array.size_replicate]; omega)
  rw [entry,if_neg hskip] at hf
  have hp : b.Ok ((2:ℝ)^(-(k*s))) := by
    rw [show -((k:ℝ)*s) = -s*k by ring,Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    exact hb
  exact finish_ok hk (numerator_ok hs (root_ok hv hs) k hl hu)
    hp (extra_ok pole k).1 (extra_ok pole k).2 hf

end Whole.Grid.Fixed.Zeta
end
end PartFixZetaFinish

/-! ## FixZeta -/
section PartFixZeta
/-! Every successful entry encloses both required endpoints, including
the separate treatment of frequency one when i ≤ -1680. -/
noncomputable section
namespace Whole.Grid.Fixed
open Real Zeta

lemma pole_widen {i : ℤ} {t : Box} (ht : t.Ok (time i)) :
    let b := inflate ((int i).divN 14).neg t.hi
    b.Ok (-((i:ℝ)/14)-time i) ∧ b.Ok (-((i:ℝ)/14)+time i) := by
  have h := ((int_ok i).divN 14 (by decide)).neg
  rw [Nat.cast_ofNat] at h
  have he := mul_nonneg Spos.le (pos_time i).le
  simp only [inflate,Box.Ok,Int.cast_add,Int.cast_sub]
  constructor <;> constructor <;> linarith only [h.1,h.2,ht.2,he]

theorem logs_ok {i : ℤ} {t : Box} {l : Array Box}
    (ht : t.Ok (time i)) (he : logs i t = some l)
    (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 224) :
    (l[k]?.getD (nat 0)).Ok (base i k - spread i k) ∧
    (l[k]?.getD (nat 0)).Ok (base i k + spread i k) := by
  rw [logs] at he
  rw [base,spread]
  by_cases hi : i ≤ -1680
  · rw [if_pos hi] at he
    obtain ⟨a,ha,h⟩ := Option.map_eq_some_iff.mp he
    rw [← h,if_pos hi,if_pos hi]
    by_cases hk : k = 1
    · have hs : 1 < a.size := by rw [table_size ha]; decide
      rw [if_pos hk,if_pos hk,hk,Array.getElem?_setIfInBounds_self,if_pos hs]
      exact pole_widen ht
    rw [if_neg hk,if_neg hk,Array.getElem?_setIfInBounds_ne (Ne.symm hk)]
    have hk' : 1 < (k:ℝ)*1 := by rw [mul_one]; exact_mod_cast (show 1 < k by omega)
    have h1 : (nat 1).Ok 1 := by simpa only [Nat.cast_one] using nat_ok 1
    have h0 := table_ok (pole:=true) h1 zero_le_one ha k hl hu hk' (by simp [hk])
    simpa only [lookup,bump,if_true,mul_one] using h0
  rw [if_neg hi] at he
  rw [if_neg hi,if_neg hi]
  have hv : ((nat 1).add t).Ok (1+time i) := by
    simpa only [Nat.cast_one] using (nat_ok 1).add ht
  have hp := lt_add_of_pos_right (1:ℝ) (pos_time i)
  have h0 := table_ok hv (by linarith) he k hl hu (scaled_gt hp hl) (by simp)
  simpa only [lookup,bump,frequency,Bool.false_eq_true,if_false,zero_add] using h0

end Whole.Grid.Fixed
end
end PartFixZeta

/-! ## FixCheck -/
section PartFixCheck
namespace Whole.Grid.Fixed
open Small
lemma cutoff_ok (k : ℕ) : Cutoff (cutoff k) := by
  unfold cutoff
  split_ifs <;> simp [Cutoff]

lemma select_ranks (t : Box) (l : Array Box) {k j : ℕ} (hk : k < 22) (hj : j ≤ 128) :
    rankGet (averages t l) (flat k j) =
      (weightBox t k).mulNN (rankGet (ranks (cutoff k) l (primeArray t)) j) := by
  have hd : flat k j / 129 = k := by unfold flat; omega
  have hr : flat k j % 129 = j := by unfold flat; omega
  unfold averages
  rw [fetch_flat hk hj]
  dsimp only
  rw [hd,hr,fetch _ _ hk]
  unfold cutoff
  split_ifs <;> rfl

lemma step_ok {i : ℤ} {v : Array Box} (he : step i = some v)
    (k : ℕ) (hk : k < 22) (j : ℕ) (hj : j ≤ 128) :
    (rankGet v (flat k j)).Ok (point lowerPower k j i) ∧
    (rankGet v (flat k j)).Ok (point upperPower k j i) := by
  unfold step at he
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
  have hx := time_ok ht
  obtain ⟨ha,hb⟩ := ranks_ok (cutoff_ok k) (logs_ok hx hl) (prime_ok hx) j hj
  have h0 {p : ℕ → ℝ} (hp : ∀ a, 0 ≤ p a) : 0 ≤ series p j :=
    (series_bounds (p:=p) (q:=p) j (fun a _ => hp a) (fun _ _ => le_rfl)).1
  rw [select_ranks _ _ hk hj]
  exact ⟨(weight_ok hx k).mulNN ha (pos_elem _ _).le (h0 (fun _ => le_max_left ..)),
    (weight_ok hx k).mulNN hb (pos_elem _ _).le (h0 (fun _ => le_max_left ..))⟩

theorem proves (h : verify = true) : Elementary :=
  sound (fun _ _ he k hk j hj => (step_ok he k hk j hj).1)
    (fun _ _ he k hk j hj => (step_ok he k hk j hj).2) h

theorem checked_classification (hcalc : verify = true) {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) :
    Main s h hs :=
  Checked.from_elementary (proves hcalc) hs hh

end Whole.Grid.Fixed
end PartFixCheck
