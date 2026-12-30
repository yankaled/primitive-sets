module
public import Mathlib.NumberTheory.Chebyshev
public import Products.KStatement
public import Mathlib.Data.Fintype.Prod

@[expose] public section

open Finset
namespace KPrim
set_option maxHeartbeats 3000000

lemma grid (k m : ℕ) (hk : 2 ≤ k) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hc : (k+1)*((k+1)*m) ≤ #P) :
    ∃ A : Finset ℕ, Strong k (↑A) ∧ #A = m*m ∧
      ∀ t ∈ A, t.primeFactors ⊆ P ∧ t = ∏ p ∈ t.primeFactors, p ∧ #t.primeFactors = k+1 := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1) × Fin ((k+1)*m)) ≤ Fintype.card P by simpa using hc)
  let g (a : Fin m × Fin m) (i : Fin (k+1)) : ℕ :=
    (f (i,⟨a.1.val + i.val*a.2.val,by
      have h := Nat.mul_le_mul (show i.val ≤ k by omega) a.2.isLt.le
      rw [Nat.add_mul,one_mul]; omega⟩)).val
  have same (a b : Fin m × Fin m) (i j : Fin (k+1)) (h : g a i = g b j) :
      i = j ∧ a.1.val+i.val*a.2.val = b.1.val+j.val*b.2.val := by
    unfold g at h
    have e := f.injective (Subtype.ext h)
    exact ⟨congrArg Prod.fst e,congrArg (fun x => x.2.val) e⟩
  let S (a : Fin m × Fin m) := univ.image (g a)
  have sub (a) : S a ⊆ P := by
    intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (f _).property
  have size (a) : #(S a) = k+1 := by
    unfold S
    rw [card_image_of_injective _ (show Function.Injective (g a) from fun i j e => (same a a i j e).1)]
    simp
  have inter (a b) (hne : a ≠ b) : #(S a ∩ S b) ≤ 1 := by
    apply card_le_one.mpr
    intro p hp' q hq
    obtain ⟨pa,pb⟩ := mem_inter.mp hp'
    obtain ⟨qa,qb⟩ := mem_inter.mp hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp pa
    obtain ⟨j,_,rfl⟩ := mem_image.mp qa
    obtain ⟨u,_,hu⟩ := mem_image.mp pb
    obtain ⟨v,_,hv⟩ := mem_image.mp qb
    obtain ⟨rfl,h1⟩ := same b a u i hu
    obtain ⟨rfl,h2⟩ := same b a v j hv
    by_cases e : u = v
    · rw [e]
    exfalso
    have h0 : ((u.val:ℤ)-v.val)*((a.2.val:ℤ)-b.2.val) = 0 := by
      have hh1 := congrArg (Nat.cast : ℕ → ℤ) h1
      have hh2 := congrArg (Nat.cast : ℕ → ℤ) h2
      push_cast at hh1 hh2
      linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact e (Fin.ext (by omega))
    have he : a.2.val = b.2.val := by omega
    rw [he] at h1
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext he))
  let t (a) := ∏ p ∈ S a, p
  have pf (a) : (t a).primeFactors = S a := Nat.primeFactors_prod (fun p h => hp p (sub a h))
  have inj : Function.Injective t := by
    intro a b he
    by_contra h
    have ha := inter a b h
    rw [← pf a, he, pf b, inter_self, size] at ha
    omega
  refine ⟨univ.image t, packing ?_ ?_, by rw [card_image_of_injective _ inj]; simp, ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    have h : #(t a).primeFactors = k+1 := by rw [pf,size]
    by_contra! hle
    interval_cases t a <;> simp at h
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    right
    rw [pf]
    refine ⟨by rw [size]; omega, ?_⟩
    intro y hy hne
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    rw [pf]
    exact inter a b (fun e => hne (congrArg t e.symm))
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    rw [pf]
    exact ⟨sub a,rfl,size a⟩
