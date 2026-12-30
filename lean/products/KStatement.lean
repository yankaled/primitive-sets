import KCutoff

/-!
The statements of the paper, including real cutoffs, and the packing
argument used for the lower bound. Strong primitivity uses multisets,
so the product can contain the same other member repeatedly.
-/
open Finset
noncomputable section
namespace KPrim

def Primitive (k : ℕ) (A : Set ℕ) : Prop :=
  (∀ t ∈ A, 1 < t) ∧ ∀ t ∈ A, ∀ B : Finset ℕ, (∀ b ∈ B, b ∈ A ∧ b ≠ t) →
    B.card ≤ k → ¬ t ∣ ∏ b ∈ B, b

def Strong (k : ℕ) (A : Set ℕ) : Prop :=
  (∀ t ∈ A, 1 < t) ∧ ∀ t ∈ A, ∀ B : Multiset ℕ, (∀ b ∈ B, b ∈ A ∧ b ≠ t) →
    B.card ≤ k → ¬ t ∣ B.prod

theorem Strong.ordinary {k : ℕ} {A : Set ℕ} (h : Strong k A) : Primitive k A := by
  refine ⟨h.1, ?_⟩
  intro t ht B hb hc hd
  apply h.2 t ht B.val (fun b h' => hb b h') hc
  rw [Finset.prod_val]
  exact hd

open Classical in
def through (A : Set ℕ) (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊ + 1)).filter (· ∈ A)

theorem mem_through {n : ℕ} {A : Set ℕ} {x : ℝ} (hx : 0 ≤ x) :
    n ∈ through A x ↔ n ∈ A ∧ (n : ℝ) ≤ x := by
  simp only [through, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx, and_comm]

def Dominates (A : Set ℕ) (r : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    (∑ t ∈ through A x, (t : ℝ) ^ (-r)) ≤
      ∑ p ∈ through {p : ℕ | p.Prime} x, (p : ℝ) ^ (-r)

theorem real_cutoff {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (ha : Primitive k A)
    {r : ℝ} (hr : (k : ℝ)⁻¹ ≤ r) : Dominates A r := by
  classical
  intro x _
  simpa only [through, Set.mem_ofPred_eq] using cutoff k hk A ha.1 ha.2 r hr ⌊x⌋₊

theorem strong_cutoff {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ} (ha : Strong k A)
    {r : ℝ} (hr : (k : ℝ)⁻¹ ≤ r) : Dominates A r :=
  real_cutoff hk ha.ordinary hr

private lemma prime_witness {p : ℕ} (hp : p.Prime) (B : Multiset ℕ)
    (hd : p ∣ B.prod) : ∃ b ∈ B, p ∣ b := by
  induction B using Multiset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons b B ih =>
    rw [Multiset.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hb | hB
    · exact ⟨b, by simp, hb⟩
    obtain ⟨c, hc, hc'⟩ := ih hB
    exact ⟨c, by simp [hc], hc'⟩

/-- Each other member can cover at most one of a member's k+1 primes.
Adjoined primes are treated separately by the first alternative. -/
theorem packing {k : ℕ} {A : Set ℕ} (ha : ∀ t ∈ A, 1 < t)
    (hp : ∀ t ∈ A, (t.Prime ∧ ∀ u ∈ A, u ≠ t → ¬ t ∣ u) ∨
      (k < t.primeFactors.card ∧ ∀ u ∈ A, u ≠ t →
        (t.primeFactors ∩ u.primeFactors).card ≤ 1)) : Strong k A := by
  refine ⟨ha, ?_⟩
  intro t ht B hb hc hd
  rcases hp t ht with ⟨htp, hex⟩ | ⟨hsize, hinter⟩
  · obtain ⟨b,hb',hdiv⟩ := prime_witness htp B hd
    exact hex b (hb b hb').1 (hb b hb').2 hdiv
  let F := fun u : ℕ => t.primeFactors ∩ u.primeFactors
  have hsub : t.primeFactors ⊆ B.toFinset.biUnion F := by
    intro p hpt
    obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hpt
    obtain ⟨b,hm,hpb⟩ := prime_witness hpr B (hdiv.trans hd)
    have hb1 := ha b (hb b hm).1
    exact mem_biUnion.mpr ⟨b, Multiset.mem_toFinset.mpr hm, mem_inter.mpr
      ⟨hpt,Nat.mem_primeFactors.mpr ⟨hpr,hpb,by omega⟩⟩⟩
  have hle : t.primeFactors.card ≤ k := calc
    _ ≤ (B.toFinset.biUnion F).card := card_le_card hsub
    _ ≤ ∑ u ∈ B.toFinset, (F u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ B.toFinset, (1 : ℕ) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨huA,hne⟩ := hb u (Multiset.mem_toFinset.mp hu)
      exact hinter u huA hne
    _ = B.toFinset.card := by simp
    _ ≤ k := B.toFinset_card_le.trans hc
  exact (not_lt_of_ge hle) hsize

#check real_cutoff
#check strong_cutoff
#check packing
#print axioms real_cutoff
#print axioms strong_cutoff
#print axioms packing
end KPrim
end
