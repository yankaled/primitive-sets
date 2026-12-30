import Crossing

/-! For summable weights, prime dominance on every finite initial interval
is equivalent to prime dominance on the full set. -/
noncomputable section
open Set Filter Topology
namespace Whole.Ordinary
open Eight

/-- Natural numbers in the real interval [2,x]. -/
def interval (x : ℝ) : Set ℕ := {n | 2 ≤ n ∧ (n : ℝ) ≤ x}

def primes : Set ℕ := {p | p.Prime}

lemma primes_eq : primes = layer 1 := by
  rw [← all_rough]
  exact Set.ext (fun p => (rough_prime_iff p).symm)

/-- The cutoff inequalities, for ordinary primitive sets. -/
def Dominates (w : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ A : Set ℕ, Primitive A →
    mass w (A ∩ interval x) ≤ mass w (primes ∩ interval x)

lemma finite_interval (x : ℝ) : (interval x).Finite := by
  apply (Set.finite_Iic ⌊x⌋₊).subset
  exact fun _ hn => Nat.le_floor hn.2

lemma extend {A : Set ℕ} (ha : Primitive A) (x : ℝ) :
    Primitive ((A ∩ interval x) ∪ (primes \ interval x)) := by
  have gt (p : ℕ) (hp : p ∈ primes \ interval x) : x < p :=
    lt_of_not_ge (fun le => hp.2 ⟨Nat.Prime.two_le hp.1,le⟩)
  constructor
  · rintro n (hn|hn)
    · exact hn.2.1
    · exact Nat.Prime.two_le hn.1
  rintro m (hm|hm) n (hn|hn) hd
  · exact ha.2 m hm.1 n hn.1 hd
  · exact ((Nat.dvd_prime hn.1).mp hd).resolve_left (by have := hm.2.1; omega)
  · have hmn : m ≤ n := Nat.le_of_dvd (by have := hn.2.1; omega) hd
    have hl : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ((gt m hm).not_ge (hl.trans hn.2.2)).elim
  · exact (Nat.prime_dvd_prime_iff_eq hm.1 hn.1).mp hd

lemma truncated_limit {w : ℕ → ℝ} (hw : Summable w) {A : Set ℕ} (ha : Primitive A) :
    Tendsto (fun x => mass w (A ∩ interval x)) atTop (𝓝 (mass w A)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun x => (A ∩ interval x).indicator w) (g := A.indicator w) hw.norm ?_ ?_
  · intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (n:ℝ)] with x hx
    by_cases hn : n ∈ A
    · exact (indicator_of_mem hn w).trans
        (indicator_of_mem (show n ∈ A ∩ interval x from ⟨hn,ha.1 n hn,hx⟩) w).symm
    · simp [hn]
  · exact Eventually.of_forall fun _ _ => norm_indicator_le_norm_self _ _

lemma cutoff_iff {w : ℕ → ℝ} (hw : Summable w) :
    Dominates w ↔ Wins w (layer 1) := by
  have hp : Primitive primes := by rw [primes_eq]; exact layer_primitive le_rfl
  rw [← primes_eq]
  constructor
  · intro h
    refine ⟨hp,fun A ha => ?_⟩
    exact le_of_tendsto_of_tendsto (truncated_limit hw ha) (truncated_limit hw hp)
      ((eventually_ge_atTop (2:ℝ)).mono fun x hx => h x hx A ha)
  intro h x _ A ha
  have hle := h.2 _ (extend ha x)
  have hd : Disjoint (A ∩ interval x) (primes \ interval x) :=
    disjoint_left.mpr fun _ hu hv => hv.2 hu.2
  have hs : primes \ interval x = primes \ (primes ∩ interval x) := by
    exact Set.ext fun _ => ⟨fun hp => ⟨hp.1,fun hm => hp.2 hm.2⟩,
      fun hp => ⟨hp.1,fun hm => hp.2 ⟨hp.1,hm⟩⟩⟩
  rw [mass_union hw hd,hs,mass_sdiff hw inter_subset_left] at hle
  linarith

lemma crossings_nonempty {s : ℝ} (hs : 1 < s) :
    (crossings s).Nonempty ↔ P 2 s 1 < P 2 s 2 := by
  constructor
  · rintro ⟨_,_,_,j,hj,hJ,_,_⟩
    by_contra! h
    have hl : J s hs ≤ 1 := (first_cut hs).2 (show Cut s 1 from ⟨le_rfl,h⟩)
    omega
  intro h
  have hi : 2 ≤ J s hs := by
    have hc : Cut s (J s hs) := (first_cut hs).1
    have hl := hc.1
    by_contra! hn
    have he : J s hs = 1 := by omega
    rw [he] at hc
    exact h.not_ge hc.2
  obtain ⟨v,⟨hv,he⟩,_⟩ := Seven.one_crossing hs le_rfl h
  exact ⟨v,hv,hs,2,le_rfl,hi,h,he⟩

end Whole.Ordinary

namespace Whole.Verified
open Ordinary Eight

theorem ordinary_cutoff_iff {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) :
    Dominates (wt s h) ↔ Wins (wt s h) (layer 1) :=
  cutoff_iff (wt_summable hs hh)

/-- All cutoff inequalities hold at every shift when the pure semiprime
mass does not exceed the prime mass. Otherwise the least crossing is
attained and is the last admissible shift. -/
theorem ordinary_cutoff {s : ℝ} (hs : 1 < s) :
    ((crossings s).Nonempty ↔ P 2 s 1 < P 2 s 2) ∧
    (∀ h, 0 ≤ h → (Dominates (wt s h) ↔ ∀ v ∈ crossings s, h ≤ v)) ∧
    (P 2 s 2 ≤ P 2 s 1 → ∀ h, 0 ≤ h → Dominates (wt s h)) ∧
    (P 2 s 1 < P 2 s 2 → IsLeast (crossings s) (threshold s) ∧
      ∀ h, 0 ≤ h → (Dominates (wt s h) ↔ h ≤ threshold s)) := by
  have he := crossings_nonempty hs
  have hb (h : ℝ) (hh : 0 ≤ h) :
      Dominates (wt s h) ↔ ∀ v ∈ crossings s, h ≤ v :=
    (ordinary_cutoff_iff hs hh).trans (Seven.prime_iff hs hh)
  refine ⟨he,hb,?_,?_⟩
  · intro hp h hh
    exact (hb h hh).mpr fun v hv => ((he.mp ⟨v,hv⟩).not_ge hp).elim
  intro hp
  obtain ⟨hl,hw,_⟩ := (corollary_seven hs).2.2.2 (he.mpr hp)
  exact ⟨hl,fun h hh => (ordinary_cutoff_iff hs hh).trans (hw h hh)⟩

end Whole.Verified
