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


def safe (S : Finset ℕ) (n : ℕ → ℕ) (i h : ℕ) :=
  ∀ U ⊆ S.erase i, #U ≤ h → ¬n i ∣ ∏ j ∈ U, n j

def holders (S : Finset ℕ) (n : ℕ → ℕ) (t p : ℕ) :=
  (S.erase t).filter fun i => p ∣ n i

def Owner (S : Finset ℕ) (n : ℕ → ℕ) (k t p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n t ∧ #(holders S n t p) < k ∧
    (∑ i ∈ holders S n t p, (n i).factorization p) < (n t).factorization p

def Dom (S : Finset ℕ) (n : ℕ → ℕ) (t d : ℕ) :=
  ∀ j ∈ S, j ≠ t → d ∣ n j → ∀ p : ℕ, p.Prime → p ∣ d →
    (n j).factorization p < (n t).factorization p

def Lab (S : Finset ℕ) (n : ℕ → ℕ) (k h t d : ℕ) :=
  1 < d ∧ d ∣ n t ∧ ¬d.Prime ∧ Dom S n t d ∧
    ∀ q : ℕ, 1 < q → q ∣ d → wt h (n t) ≤ (q:ℝ) ^ beta k / d

lemma cancel_val {r m p : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hpp : p.Prime) (hp : p ∣ r / r.gcd m) :
    (r / r.gcd m).factorization p + m.factorization p = r.factorization p := by
  have hd : 0 < r / r.gcd m :=
    Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hr)
  have h := hpp.factorization_pos_of_dvd hd.ne' hp
  rw [Nat.factorization_div (Nat.gcd_dvd_left r m), Nat.factorization_gcd hr.ne' hm.ne',
      Finsupp.tsub_apply, Finsupp.inf_apply] at h ⊢
  omega

lemma current_label (S : Finset ℕ) (n : ℕ → ℕ) (k t h : ℕ)
    (hn : ∀ j ∈ S, 1 < n j) (hk : h ≤ k) (hno : ∀ p, ¬Owner S n k t p)
    (l r : ℕ) (U : Finset ℕ)
    (hl : 0 < l) (hr : 1 < r) (hu : U ⊆ S.erase t) (hcount : #U + l = h)
    (hsafe : ∀ V ⊆ S.erase t, Disjoint U V → #V ≤ l → ¬r ∣ ∏ j ∈ V, n j)
    (hval : ∀ p : ℕ, p.Prime → p ∣ r →
      r.factorization p + (∑ j ∈ U, (n j).factorization p) ≤ (n t).factorization p)
    (hdvd : r ∣ n t) (hw : wt h (n t) ≤ wt l r) :
    ∃ d, Lab S n k h t d := by
  classical
  induction l using Nat.strong_induction_on generalizing r U with
  | ind l ih =>
    obtain ⟨d,hd,hdr,hb,hc⟩ := big_bin r l hr hl
    by_cases hav : ∃ j ∈ S.erase t, j ∉ U ∧ d ∣ n j
    · obtain ⟨j,hj,hju,hdj⟩ := hav
      have hj' := (mem_erase.mp hj).2
      have hnj := hn j hj'
      let g := r.gcd (n j)
      let m := r / g
      have hg : g ∣ r := Nat.gcd_dvd_left _ _
      have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hmp : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hg) hgp
      have hgm : g * m = r := Nat.mul_div_cancel' hg
      have hmd : m ∣ r := Nat.div_dvd_of_dvd hg
      have h1 : 1 < m := by
        by_contra! h
        have he : g = r := by rw [show m = 1 by omega, mul_one] at hgm; exact hgm
        apply hsafe {j} (singleton_subset_iff.mpr hj) (by simpa) (by simpa)
        rw [prod_singleton, ← he]
        exact Nat.gcd_dvd_right _ _
      have ha : m * d ≤ r := by
        have hle := Nat.le_of_dvd hgp (Nat.dvd_gcd hdr hdj)
        rw [mul_comm m]
        exact (Nat.mul_le_mul_right _ hle).trans_eq hgm
      have hl1 : 1 < l := by
        by_contra! hx
        rw [show l = 1 by omega,pow_one] at hb
        nlinarith
      refine ih (l-1) (by omega) m (insert j U) (by omega) h1
        (insert_subset hj hu) (by rw [card_insert_of_notMem hju]; omega) ?_ ?_
        (hmd.trans hdvd) (hw.trans (drop_cost hr hd h1 hl1 hb ha))
      · intro V hv hdis hvsize hdiv
        have hd' := Finset.disjoint_insert_left.mp hdis
        apply hsafe (insert j V) (insert_subset hj hv)
          (Finset.disjoint_insert_right.mpr ⟨hju,hd'.2⟩)
          (by rw [card_insert_of_notMem hd'.1]; omega)
        rw [prod_insert hd'.1]
        exact hgm ▸ (mul_dvd_mul (show g ∣ n j from Nat.gcd_dvd_right _ _) hdiv)
      · intro p hp hpm
        have eq : m.factorization p + (n j).factorization p = r.factorization p :=
          cancel_val (by omega) (by omega) hp hpm
        rw [sum_insert hju, ← add_assoc, eq]
        exact hval p hp (hpm.trans hmd)
    · have hh : ∀ j ∈ S.erase t, d ∣ n j → j ∈ U := by
        intro j hj hjd
        by_contra hju
        exact hav ⟨j,hj,hju,hjd⟩
      have hv : ∀ p : ℕ, p.Prime → p ∣ d →
          (∑ j ∈ U, (n j).factorization p) < (n t).factorization p := by
        intro p hp hpd
        have hpr := hpd.trans hdr
        have := hp.factorization_pos_of_dvd (by omega : r ≠ 0) hpr
        have := hval p hp hpr
        omega
      refine ⟨d,hd,hdr.trans hdvd,?_,?_,?_⟩
      · intro hp
        have hs : holders S n t d ⊆ U := fun j hj =>
          hh j (mem_filter.mp hj).1 (mem_filter.mp hj).2
        apply hno d
        refine ⟨hp,hdr.trans hdvd,by have := card_le_card hs; omega,?_⟩
        exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
          (hv d hp (dvd_refl _))
      · intro j hj hjt hdj p hp hpd
        apply lt_of_le_of_lt _ (hv p hp hpd)
        exact single_le_sum (f := fun i => (n i).factorization p) (fun _ _ => Nat.zero_le _)
          (hh j (mem_erase.mpr ⟨hjt,hj⟩) hdj)
      · intro q hq hqd
        refine (hw.trans (bin_cost hr hd hl hq (hc q hq hqd))).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.le)
        exact sub_le_sub_left (inv_anti₀ (by positivity : 0 < (l:ℝ))
          (by exact_mod_cast (by omega : l ≤ k))) _


lemma lab_exists {S : Finset ℕ} {n : ℕ → ℕ} {k t h : ℕ}
    (hn : ∀ j ∈ S, 1 < n j) (ht : t ∈ S) (hh : 0 < h) (hk : h ≤ k)
    (hs : safe S n t h) (hno : ∀ p, ¬Owner S n k t p) :
    ∃ d, Lab S n k h t d := by
  refine current_label S n k t h hn hk hno h (n t) ∅ hh (hn t ht)
    (empty_subset _) (by simp) (fun V hv _ => hs V hv) ?_ (dvd_refl _) le_rfl
  simp

def Fixed (I : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ i ∈ I, ∀ j ∈ I, e i ∣ e j →
    (∀ q : ℕ, q.Prime → q ∣ e j → q ∣ e i) → i = j

lemma fixed_labels {S : Finset ℕ} {n h d : ℕ → ℕ} {k : ℕ}
    (hn : ∀ j ∈ S, 1 < n j) (hd : ∀ i ∈ S, Lab S n k (h i) i (d i)) :
    Fixed S d := by
  intro i hi j hj hij hsup
  by_contra hne
  have h1 := hd i hi
  have h2 := hd j hj
  have hv := h1.2.2.2.1 j hj (Ne.symm hne) (hij.trans h2.2.1)
  have hnd : d j ∣ n i := by
    have hi' := hn i hi
    have hj' := hn j hj
    have hdj := h2.1
    apply (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp
    intro q
    by_cases hq : q.Prime
    · by_cases hqj : q ∣ d j
      · have hle := (Nat.factorization_le_iff_dvd (by omega : d j ≠ 0)
          (by omega : n j ≠ 0)).mpr h2.2.1
        exact (hle q).trans (hv q hq (hsup q hq hqj)).le
      · rw [Nat.factorization_eq_zero_of_not_dvd hqj]; omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; omega
  have hq := Nat.minFac_prime h1.1.ne'
  exact (hv _ hq (Nat.minFac_dvd _)).asymm (h2.2.2.2.1 i hi hne hnd _ hq
    ((Nat.minFac_dvd _).trans hij))
