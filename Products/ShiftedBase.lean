module
public import Products.KLower

@[expose] public section

/-! The shifted cutoff problem. Given a fixed shift, the critical exponent
for k ≥ 2 stays the same. The local comparison and the lower bound use the
stronger version of primitivity, allowing repetitions. -/
open Filter Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 4000000

def shifted (s h : ℝ) (n : ℕ) := (n:ℝ)^(-s) / (Real.log n + h)
def ShiftedDominates (A : Set ℕ) (s h : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    (∑ t ∈ through A x, shifted s h t) ≤
      ∑ p ∈ through {p : ℕ | p.Prime} x, shifted s h p

lemma log_nn (n : ℕ) : 0 ≤ Real.log n := by
  by_cases h : n = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))

lemma shifted_nn {s h : ℝ} (hh : 0 ≤ h) (n : ℕ) : 0 ≤ shifted s h n :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (log_nn n) hh)

theorem shifted_cutoff {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (ha : Primitive k A)
    {s h : ℝ} (hh : 0 ≤ h) (hs : (k:ℝ)⁻¹ ≤ s) : ShiftedDominates A s h := by
  classical
  intro x hx
  let F := through A x
  have mx : 0 ≤ x := by linarith
  have hF (i : ℕ) (hi : i ∈ F) := (mem_through mx).mp hi
  let g := fun i : ℕ => (i:ℝ)^((k:ℝ)⁻¹-s) / (Real.log i + h)
  have hg : ∀ i, 0 ≤ g i := fun i =>
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (log_nn i) hh)
  have hd : ∀ n ∈ F, ∀ p ∈ n.primeFactors, g n ≤ g p := by
    intro n _ p hp
    obtain ⟨hpr,hpd,h0⟩ := Nat.mem_primeFactors.mp hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp0 : (0:ℝ) < p := by linarith
    have hpn : (p:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpd
    have hp' := add_pos_of_pos_of_nonneg (Real.log_pos hp1) hh
    have hle := add_le_add_left (Real.log_le_log hp0 hpn) h
    exact (div_le_div_iff₀ (hp'.trans_le hle) hp').mpr
      (mul_le_mul (Real.rpow_le_rpow_of_nonpos hp0 hpn (sub_nonpos.mpr hs))
        hle hp'.le (Real.rpow_nonneg hp0.le _))
  have H := transfer k hk F (fun i hi => ha.1 i (hF i hi).1)
    (fun t ht B hb => ha.2 t (hF t ht).1 B (fun b hbb =>
      ⟨(hF b (mem_erase.mp (hb hbb)).2).1,(mem_erase.mp (hb hbb)).1⟩)) g hg hd
  have eq : ∀ i : ℕ, 0 < i → wt k i * g i = shifted s h i := by
    intro i hi
    unfold wt g shifted
    rw [← mul_div_assoc,← Real.rpow_add (by positivity),sub_eq_add_neg,neg_add_cancel_left]
  refine le_trans (le_of_eq (sum_congr (rfl : through A x = F)
    (fun i hi => (eq i (Nat.zero_lt_of_lt (ha.1 i (hF i hi).1))).symm))) (H.trans ?_)
  apply le_trans (b := ∑ p ∈ F.biUnion Nat.primeFactors, shifted s h p)
  · apply le_of_eq
    apply sum_congr rfl
    intro p hp
    obtain ⟨_,_,hp⟩ := mem_biUnion.mp hp
    exact eq p (Nat.mem_primeFactors.mp hp).1.pos
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => shifted_nn hh p)
  intro p hp
  obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
  obtain ⟨hpr,hpd,h0⟩ := Nat.mem_primeFactors.mp hpi
  have hpi' : (p:ℝ) ≤ i := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpd
  exact (mem_through mx).mpr ⟨hpr,hpi'.trans (hF i hi).2⟩

lemma shifted_local {k : ℕ} {s h : ℝ} (hh : 0 ≤ h) (hu : ∀ A, Strong k A → ShiftedDominates A s h)
    (A P : Finset ℕ) (ha : Strong k ↑A) (hs : ∀ t ∈ A, t.primeFactors ⊆ P) :
    ∑ t ∈ A, shifted s h t ≤ ∑ p ∈ P, shifted s h p := by
  classical
  let x : ℝ := ↑(A.sup id + 2)
  have hx : 2 ≤ x := by unfold x; exact_mod_cast (show 2 ≤ A.sup id + 2 by omega)
  let Q := through {p : ℕ | p.Prime} x
  let R := Q \ P
  have hq : ∀ p ∈ R, p.Prime ∧ ¬p ∈ P := by
    intro p hp
    exact ⟨((mem_through (by linarith : 0 ≤ x)).mp (mem_sdiff.mp hp).1).1,(mem_sdiff.mp hp).2⟩
  have hn : ∀ p ∈ R, ∀ t ∈ A, ¬p ∣ t := by
    intro p hp t ht hd
    have := ha.1 t ht
    exact (hq p hp).2 (hs t ht (Nat.mem_primeFactors.mpr ⟨(hq p hp).1,hd,by omega⟩))
  have he : ∀ U ⊆ R, Strong k ↑(U ∪ A : Finset ℕ) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simpa using fun (_ : (∅ : Finset ℕ) ⊆ R) => ha
    | @insert p U hu ih =>
      intro h
      obtain ⟨hp,hsu⟩ := insert_subset_iff.mp h
      rw [insert_union]
      apply extend (ih hsu) p (hq p hp).1
      intro t ht hd
      rcases mem_union.mp ht with hm | hm
      · exact hu (((hq t (hsu hm)).1.eq_one_or_self_of_dvd p hd).resolve_left (hq p hp).1.ne_one ▸ hm)
      exact hn p hp t hm hd
  have hdis : Disjoint R A := disjoint_left.mpr fun p hp ht => hn p hp p ht (dvd_refl _)
  have eq : through (↑(R ∪ A : Finset ℕ)) x = R ∪ A := by
    ext n
    rw [mem_through (by linarith : 0 ≤ x)]
    refine and_iff_left_of_imp ?_
    intro h
    rcases mem_union.mp h with hm | hm
    · exact ((mem_through (by linarith : 0 ≤ x)).mp (mem_sdiff.mp hm).1).2
    have hh : n ≤ A.sup id := le_sup (f:=id) hm
    unfold x; exact_mod_cast (show n ≤ A.sup id + 2 by omega)
  have main := hu _ (he R (Subset.refl _)) x hx
  rw [eq,sum_union hdis] at main
  apply le_of_add_le_add_left (main.trans ?_)
  have hd : Disjoint R P := disjoint_left.mpr fun p hp => (hq p hp).2
  rw [← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => shifted_nn hh p)
  intro p hp
  by_cases hpp : p ∈ P
  · exact mem_union_right _ hpp
  exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hpp⟩)

end KPrim
