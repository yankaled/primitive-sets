import CrossingBase
import Verified

/-! Corollary 7. The universal comparison with crossing heights includes
the empty family, in which case every nonnegative shift is allowed. -/
noncomputable section
open Set
namespace Whole.Seven
open Eight
variable {s h v : ℝ} {j : ℕ}

def Eligible (s : ℝ) (hs : 1 < s) (j : ℕ) : Prop :=
  2 ≤ j ∧ j ≤ J s hs ∧ P 2 s 1 < P 2 s j

lemma pure_strict (hs : 1 < s) (hh : 0 ≤ h) (hj : 2 ≤ j)
    (hp : P 2 s j ≤ P 2 s 1) : U 2 j s h < U 2 1 s h := by
  have he : j-1+1 = j := by omega
  simpa only [he] using strict_later Nat.prime_two (j:=1) (show 0 < j-1 by omega)
    hs hh (Or.inr one_pos) (by simpa only [he] using hp)

lemma finite_crossings (hs : 1 < s) : (crossings s).Finite := by
  let S (j : ℕ) := {h | Eligible s hs j ∧ Meets s j h}
  have hf (j : ℕ) (_ : j ∈ Icc 2 (J s hs)) : (S j).Finite := by
    apply Set.Subsingleton.finite
    rintro u ⟨hu,hu'⟩ v ⟨_,hv⟩
    exact (one_crossing hs hu.1 hu.2.2).unique hu' hv
  apply ((Set.finite_Icc 2 (J s hs)).biUnion (t:=S) hf).subset
  rintro h ⟨hh,_,j,hj,hJ,hp,he⟩
  exact mem_iUnion₂.mpr ⟨j,⟨hj,hJ⟩,⟨hj,hJ,hp⟩,hh,he⟩

lemma least_crossing (hs : 1 < s) (hn : (crossings s).Nonempty) :
    IsLeast (crossings s) (threshold s) := by
  let S := (finite_crossings hs).toFinset
  have mem (x : ℝ) : x ∈ S ↔ x ∈ crossings s := Set.Finite.mem_toFinset _
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S id ⟨u,(mem u).mpr hu⟩
  have hl : IsLeast (crossings s) v :=
    ⟨(mem v).mp hv,fun x hx => hmin x ((mem x).mpr hx)⟩
  rwa [threshold,hl.csInf_eq]

lemma prime_iff (hs : 1 < s) (hh : 0 ≤ h) :
    Wins (wt s h) (layer 1) ↔ ∀ v ∈ crossings s, h ≤ v := by
  constructor
  · rintro hw v ⟨hv,_,j,hj,_,_,he⟩
    by_contra! hl
    have hi := rise hs hv.le hl hj he.ge
    simp only [U,all_rough] at hi
    exact hi.not_ge (hw.2 _ (layer_primitive (by omega : 1 ≤ j)))
  intro hb
  apply (Verified.winners hs hh _).mpr
  refine ⟨1,le_rfl,(first_cut hs).1.1,rfl,?_⟩
  intro j hj hJ
  by_cases e : j = 1
  · subst j
    exact le_rfl
  have hj' : 2 ≤ j := by omega
  suffices U 2 j s h ≤ U 2 1 s h by simpa only [U,all_rough] using this
  rcases lt_or_ge (P 2 s 1) (P 2 s j) with hp | hp
  · obtain ⟨v,⟨hv,he⟩,_⟩ := one_crossing hs hj' hp
    rcases (hb v ⟨hv,hs,j,hj',hJ,hp,he⟩).eq_or_lt with rfl|hlt
    · exact he.le
    exact le_of_not_gt (fun hg => (rise hs hh hlt hj' hg.le).ne he.symm)
  exact (pure_strict hs hh hj' hp).le

lemma winners_at (hs : 1 < s) (hl : IsLeast (crossings s) v) (A : Set ℕ) :
    Wins (wt s v) A ↔ A = layer 1 ∨
      ∃ j, Eligible s hs j ∧ Meets s j v ∧ A = layer j := by
  have hv : 0 < v := hl.1.1
  have hw := (prime_iff hs hv.le).mpr hl.2
  constructor
  · intro hA
    obtain ⟨j,hj,hJ,rfl,_⟩ := (Verified.winners hs hv.le A).mp hA
    by_cases he : j = 1
    · exact Or.inl (congrArg layer he)
    have hj' : 2 ≤ j := by omega
    have eq : U 2 j s v = U 2 1 s v := by
      simp only [U,all_rough]
      exact le_antisymm (hw.2 _ hA.1) (hA.2 _ hw.1)
    exact Or.inr ⟨j,⟨hj',hJ,lt_of_not_ge (fun h => (pure_strict hs hv.le hj' h).ne eq)⟩,
      ⟨hv,eq⟩,rfl⟩
  · rintro (rfl|⟨j,hj,⟨_,he⟩,rfl⟩)
    · exact hw
    · simp only [U,all_rough] at he
      exact ⟨layer_primitive (le_trans (by decide : 1 ≤ 2) hj.1),
        fun B hB => (hw.2 B hB).trans_eq he.symm⟩

end Whole.Seven

namespace Whole.Verified
open Seven Eight

/-- All exponents in Corollary 7. The condition indexed by the empty set
is true for every h. Otherwise the minimum is attained at threshold s. -/
theorem corollary_seven {s : ℝ} (hs : 1 < s) :
    (∀ j, Eligible s hs j → ∃! h, Meets s j h) ∧
    (crossings s).Finite ∧
    (∀ h : ℝ, 0 ≤ h → (Wins (wt s h) (layer 1) ↔ ∀ v ∈ crossings s, h ≤ v)) ∧
    ((crossings s).Nonempty →
      IsLeast (crossings s) (threshold s) ∧
      (∀ h : ℝ, 0 ≤ h → (Wins (wt s h) (layer 1) ↔ h ≤ threshold s)) ∧
      (∀ A, Wins (wt s (threshold s)) A ↔ A = layer 1 ∨
        ∃ j, Eligible s hs j ∧ Meets s j (threshold s) ∧ A = layer j)) := by
  refine ⟨fun _ hj => one_crossing hs hj.1 hj.2.2,finite_crossings hs,
    fun _ hh => prime_iff hs hh,?_⟩
  intro hn
  have hl := least_crossing hs hn
  refine ⟨hl,?_,winners_at hs hl⟩
  intro h hh
  rw [prime_iff hs hh]
  exact ⟨fun H => H _ hl.1,fun hh' v hv => hh'.trans (hl.2 hv)⟩

end Whole.Verified

