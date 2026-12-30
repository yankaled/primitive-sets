module
public import Products.KTerminal

@[expose] public section

open Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false


-- x is the reciprocal of the product of the multipliers p*c_p already used.
structure FactorOK (k h n : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  cap : x ≤ 5/4
  initial : h = k → x ≤ 1
  even : 2 ∣ n → x ≤ 1
  evenLater : 2 ∣ n → h < k → x ≤ 4/5

lemma FactorOK.next {k h n p m : ℕ} {x : ℝ} (hx : FactorOK k h n x)
    (hk : 3 ≤ k) (hh : h ≤ k) (hd : p ∣ n) (hm : m ∣ n) (hp : ¬p ∣ m) :
    FactorOK k (h-1) m (x / mult p) := by
  have hc := mult_pos p
  have h1 := hx.pos
  have h2 := hx.cap
  have h3 : h-1 ≠ k := by omega
  constructor
  · positivity
  · unfold mult; split
    · rename_i he; subst p; linarith [hx.even hd]
    · linarith
  · exact fun he => (h3 he).elim
  · intro he
    have hne : p ≠ 2 := fun heq => hp (heq.symm ▸ he)
    simp [mult,hne]; linarith
  · intro he _
    have hne : p ≠ 2 := fun heq => hp (heq.symm ▸ he)
    simp [mult,hne]; linarith [hx.even (he.trans hm)]

lemma FactorOK.one {k h n p : ℕ} {x : ℝ} (hx : FactorOK k h n x)
    (hk : 3 ≤ k) (hd : p ∣ n) (he : h = 1) : x ≤ mult p := by
  unfold mult
  split
  · rename_i hu; subst p; exact hx.evenLater hd (by omega)
  · exact hx.cap

def nextN (n : ℕ → ℕ) (t p i : ℕ) : ℕ :=
  if p ∣ n i then n i / Nat.gcd (n i) (n t) else n i

def nextH (n h : ℕ → ℕ) (p i : ℕ) : ℕ := if p ∣ n i then h i - 1 else h i
def nextX (n : ℕ → ℕ) (x : ℕ → ℝ) (p i : ℕ) : ℝ :=
  if p ∣ n i then x i / mult p else x i

variable {S P : Finset ℕ} {n h : ℕ → ℕ} {x : ℕ → ℝ} {k t p i : ℕ}

lemma next_dvd (n : ℕ → ℕ) (t p i : ℕ) : nextN n t p i ∣ n i := by
  unfold nextN
  split
  · exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  · exact dvd_refl _

lemma next_safe (ht : t ∈ S) (hi : i ∈ S.erase t)
    (hs : safe S n i (h i)) (hh : 0 < h i) (p : ℕ) :
    safe (S.erase t) (nextN n t p) i (nextH n h p i) := by
  intro U hu hcard hd
  have hsub : U ⊆ S.erase i := fun j hj =>
    mem_erase.mpr ⟨(mem_erase.mp (hu hj)).1, (mem_erase.mp (mem_erase.mp (hu hj)).2).2⟩
  have hnt : t ∉ U := fun htu => (mem_erase.mp (mem_erase.mp (hu htu)).2).1 rfl
  have hv := hd.trans (Finset.prod_dvd_prod_of_dvd (nextN n t p) n (s := U)
    (fun j _ => next_dvd n t p j))
  unfold nextH at hcard
  unfold nextN at hv
  by_cases hpd : p ∣ n i
  · simp only [hpd, ite_true] at hcard hv
    apply hs (insert t U) (insert_subset (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hi).1,ht⟩) hsub)
      (by rw [card_insert_of_notMem hnt]; omega)
    rw [prod_insert hnt]
    have hu := mul_dvd_mul (Nat.gcd_dvd_right (n i) (n t)) hv
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hu
  · simp only [hpd, ite_false] at hcard hv
    exact hs U hsub hcard hv

lemma next_large (ht : t ∈ S) (hi : i ∈ S.erase t)
    (hn : 1 < n i) (hs : safe S n i (h i)) (hh : 0 < h i) (p : ℕ) :
    1 < nextN n t p i := by
  have ha : 0 < nextN n t p i := by
    unfold nextN; split
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ (by omega))
    · omega
  by_contra! hx
  apply next_safe ht hi hs hh p ∅ (empty_subset _) (by simp)
  rw [show nextN n t p i = 1 by omega]
  exact one_dvd _

lemma owner_val (hn : ∀ j ∈ S, 1 < n j) (ho : Owner S n k t p) :
    #(holders S n t p) + 1 ≤ (n t).factorization p := by
  have hle : ∑ _j ∈ holders S n t p, (1:ℕ) ≤
      ∑ j ∈ holders S n t p, (n j).factorization p := by
    apply sum_le_sum
    intro j hj
    have h := hn j (mem_erase.mp (mem_filter.mp hj).1).2
    exact ho.1.factorization_pos_of_dvd (by omega) (mem_filter.mp hj).2
  simp only [sum_const,smul_eq_mul,mul_one] at hle
  exact Nat.succ_le_of_lt (hle.trans_lt ho.2.2.2)

lemma next_clear (ht : t ∈ S) (hn : ∀ j ∈ S, 1 < n j) (ho : Owner S n k t p)
    (hi : i ∈ S.erase t) : ¬ p ∣ nextN n t p i := by
  intro hd
  have hpi := hd.trans (next_dvd n t p i)
  have hmem : i ∈ holders S n t p := mem_filter.mpr ⟨hi,hpi⟩
  have hh := (single_le_sum (f:=fun j => (n j).factorization p)
    (fun _ _ => Nat.zero_le _) hmem).trans_lt ho.2.2.2
  simp only [nextN,hpi,ite_true] at hd
  have ht' := hn t ht
  have hi' := hn i (mem_erase.mp hi).2
  have := cancel_val (by omega : 0 < n i) (by omega : 0 < n t) ho.1 hd
  omega

lemma owner_cost (hk : 3 ≤ k) (ht : t ∈ S) (hn : ∀ j ∈ S, 1 < n j)
    (ho : Owner S n k t p) (hh : 0 < h t ∧ h t ≤ k) (hx : FactorOK k (h t) (n t) (x t)) :
    debt k (h t) (x t) (n t) + (#(holders S n t p):ℝ) * (price p/k) ≤ wt k p := by
  have hnt := hn t ht
  have hd := (ho.1.pow_dvd_iff_le_factorization (by omega : n t ≠ 0)).mpr (owner_val hn ho)
  have hle := Nat.le_of_dvd (by omega : 0 < n t) hd
  have hp := ho.1.pos
  refine le_trans (add_le_add_left ?_ _) (budget ho.1.one_lt hk ho.2.2.1)
  refine (debt_le hnt hh.1 hh.2 hx.pos hx.cap hx.initial).trans ?_
  have h1 : wt (h t) (n t) ≤ wt k (n t) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hnt.le) (neg_le_neg (inv_anti₀ (by exact_mod_cast hh.1 : (0:ℝ)<h t)
      (by exact_mod_cast hh.2)))
  exact h1.trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hle)
    (neg_nonpos.mpr (by positivity)))

lemma others_cost (hk : 3 ≤ k) (ht : t ∈ S) (hn : ∀ j ∈ S, 1 < n j)
    (hs : ∀ j ∈ S, safe S n j (h j)) (ho : Owner S n k t p)
    (hh : ∀ j ∈ S, 0 < h j ∧ h j ≤ k) (hx : ∀ j ∈ S, FactorOK k (h j) (n j) (x j)) :
    (∑ j ∈ S.erase t, debt k (h j) (x j) (n j)) ≤
    (#(holders S n t p):ℝ) * (price p/k) +
      ∑ j ∈ S.erase t, debt k (nextH n h p j) (nextX n x p j) (nextN n t p j) := by
  have heq : (#(holders S n t p):ℝ) * (price p/k) =
      ∑ j ∈ S.erase t, if p ∣ n j then (price p/k) else (0:ℝ) := by
    rw [← sum_filter, sum_const,nsmul_eq_mul]; rfl
  rw [heq,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_erase.mp hj).2
  by_cases hd : p ∣ n j
  · simp only [hd,ite_true,nextH,nextX]
    have hhj := (hh j hj').1
    apply debt_step (by omega) ho.1.one_lt (hn j hj')
      (next_large ht hj (hn j hj') (hs j hj') hhj p) _ hhj
      (hx j hj').pos ((hx j hj').one hk hd)
    have hp := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (n t)
      (by have := hn j hj'; omega : 0 < n j)) (Nat.dvd_gcd hd ho.2.1)
    simp only [nextN,hd,ite_true]
    exact (Nat.mul_le_mul_right _ hp).trans_eq (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
  · simp [nextH,nextX,nextN,hd]
