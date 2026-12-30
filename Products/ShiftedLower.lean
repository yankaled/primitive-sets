module
public import Products.ShiftedBase

@[expose] public section

open Filter Finset Real
noncomputable section
namespace KPrim
set_option maxHeartbeats 4000000

/-- The same finite transfer argument as in KCutoff, applied to a
hypothetical universal shifted bound and hereditarily strong sets. -/
lemma shifted_transfer {k : ℕ} {s h : ℝ} (hh : 0 ≤ h)
    (hu : ∀ A, Strong k A → ShiftedDominates A s h) (A : Finset ℕ)
    (ha : Strong k ↑A)
    (g : ℕ → ℝ) (hg : ∀ n : ℕ, 0 ≤ g n)
    (hd : ∀ n ∈ A, ∀ p ∈ n.primeFactors, g n ≤ g p) :
    ∑ t ∈ A, shifted s h t * g t ≤ ∑ p ∈ A.biUnion Nat.primeFactors, shifted s h p * g p := by
  classical
  induction A using Finset.strongInductionOn generalizing g with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hE | hE
    · simp [hE]
    obtain ⟨a,haA,hmin⟩ := exists_min_image A g hE
    let f := fun n => max 0 (g n - g a)
    have hf : ∀ n, 0 ≤ f n := fun _ => le_max_left _ _
    have hsub := erase_subset a A
    have sub : Strong k ↑(A.erase a) := by
      refine ⟨fun t ht => ha.1 t (hsub ht),?_⟩
      intro t ht B hb
      exact ha.2 t (hsub ht) B (fun b hbb => ⟨hsub (hb b hbb).1,(hb b hbb).2⟩)
    have ih' := ih (A.erase a) (erase_ssubset haA) sub
      f hf (fun n hn p hp => max_le_max le_rfl (show g n - g a ≤ g p - g a by linarith [hd n (hsub hn) p hp]))
    let P := A.biUnion Nat.primeFactors
    have hPP : (A.erase a).biUnion Nat.primeFactors ⊆ P := by
      intro p hp
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨i,hsub hi,hp⟩
    have he : ∑ t ∈ A, shifted s h t * f t ≤ ∑ p ∈ P, shifted s h p * f p := by
      rw [← add_sum_erase A _ haA, show f a = 0 by simp [f],mul_zero,zero_add]
      refine ih'.trans (sum_le_sum_of_subset_of_nonneg hPP ?_)
      intro p _ _
      exact mul_nonneg (shifted_nn hh p) (hf p)
    have hmain : ∑ t ∈ A, shifted s h t ≤ ∑ p ∈ P, shifted s h p :=
      shifted_local hh hu A P ha (fun t ht p hp => mem_biUnion.mpr ⟨t,ht,hp⟩)
    have hadd := add_le_add (mul_le_mul_of_nonneg_right hmain (hg a)) he
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib] at hadd
    have heq : ∀ i, g a ≤ g i → shifted s h i * g a + shifted s h i * f i = shifted s h i * g i := by
      intro i hi
      unfold f
      rw [max_eq_right (sub_nonneg.mpr hi)]
      ring
    refine le_trans (le_of_eq (sum_congr rfl (fun i hi => (heq i (hmin i hi)).symm))) ?_
    refine hadd.trans (le_of_eq (sum_congr rfl ?_))
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact heq p ((hmin i hi).trans (hd i hi p hp))

/-- Above an explicit logarithmic threshold, multiplying a shifted
weight by this factor gives a smaller pure power weight relative to
each of its prime factors. -/
lemma multiplier_decreases {s r h : ℝ} (hsr : s < r) (hh : 0 ≤ h)
    {x y : ℝ} (hx : 1 < x) (hy : x ≤ y) (hl : (r-s)⁻¹ ≤ log x) :
    y^(s-r) * (log y+h) ≤ x^(s-r) * (log x+h) := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hy
  have hd := sub_pos.mpr hsr
  have h0 : 0 < log x+h := add_pos_of_pos_of_nonneg (log_pos hx) hh
  have hb : 1 ≤ (r-s) * (log x+h) := by
    rw [mul_comm, ← div_le_iff₀ hd, one_div]
    exact hl.trans (le_add_of_nonneg_right hh)
  have hdif : 0 ≤ log y - log x := sub_nonneg.mpr (log_le_log hx0 hy)
  have hm : log y+h ≤ Real.exp ((log y-log x)*(r-s)) * (log x+h) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h0.le)
    nlinarith only [mul_le_mul_of_nonneg_left hb hdif]
  refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hy0.le _)).trans_eq ?_
  rw [← mul_assoc, Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hx0, ← Real.exp_add]
  congr 2
  ring

lemma large_local {k : ℕ} {s r h : ℝ} (hsr : s < r) (hh : 0 ≤ h)
    (hu : ∀ A, Strong k A → ShiftedDominates A s h)
    (A P : Finset ℕ) (ha : Strong k ↑A) (hs : ∀ t ∈ A, t.primeFactors ⊆ P)
    (hl : ∀ p ∈ P, (r-s)⁻¹ ≤ log p) :
    ∑ t ∈ A, (t:ℝ)^(-r) ≤ ∑ p ∈ P, (p:ℝ)^(-r) := by
  let g (n : ℕ) := (n:ℝ)^(s-r) * (log n+h)
  have hg : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (add_nonneg (log_nn n) hh)
  have hd : ∀ n ∈ A, ∀ p ∈ n.primeFactors, g n ≤ g p := by
    intro n hn p hp
    obtain ⟨hpr,hpd,h0⟩ := Nat.mem_primeFactors.mp hp
    exact multiplier_decreases hsr hh (by exact_mod_cast hpr.one_lt)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hpd) (hl p (hs n hn hp))
  have he (n : ℕ) (hn : 1 < n) : shifted s h n * g n = (n:ℝ)^(-r) := by
    have hn1 : (1:ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < log n+h := add_pos_of_pos_of_nonneg (log_pos hn1) hh
    unfold shifted g
    rw [mul_comm ((n:ℝ)^(s-r)), ← mul_assoc, div_mul_cancel₀ _ hpos.ne',
      ← Real.rpow_add (by linarith : 0 < (n:ℝ)), sub_eq_add_neg, neg_add_cancel_left]
  have hh' := shifted_transfer hh hu A ha g hg hd
  refine le_trans (le_of_eq (sum_congr rfl (fun i hi => (he i (ha.1 i hi)).symm))) (hh'.trans ?_)
  refine le_trans (b := ∑ p ∈ A.biUnion Nat.primeFactors, (p:ℝ)^(-r)) ?_ ?_
  · apply le_of_eq
    apply sum_congr rfl
    intro p hp
    obtain ⟨_,_,hp⟩ := mem_biUnion.mp hp
    exact he p (Nat.mem_primeFactors.mp hp).1.one_lt
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
  exact hs n hn hp

/-- The affine packing also covers k = 1. Two different rows intersect in at most one prime. -/
private lemma grid_positive (k m : ℕ) (hk : 1 ≤ k) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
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

/-- No shifted universal cutoff bound holds below 1/k, even on strong sets.
Choose an intermediate positive power r. Only large primes are needed. -/
theorem shifted_required {k : ℕ} (hk : 1 ≤ k) {s h : ℝ} (hh : 0 ≤ h)
    (hu : ∀ A, Strong k A → ShiftedDominates A s h) : (k:ℝ)⁻¹ ≤ s := by
  by_contra! hlt'
  have hk0 : (0:ℝ) < k := by positivity
  obtain ⟨r,hr',hlt⟩ := exists_between (max_lt (inv_pos.mpr hk0) hlt')
  obtain ⟨hr0,hsr⟩ := max_lt_iff.mp hr'
  have hr := hr0.le
  have hkr : r * k < 1 := by simpa using (lt_div_iff₀ hk0).mp (show r < 1 / (k:ℝ) by simpa using hlt)
  have h1 : (0:ℝ) < 1+r := by positivity
  obtain ⟨a,ha,hb⟩ := exists_between
    (show (((k:ℝ)+1)*r)/(1+r) < 1 by rw [div_lt_iff₀ h1]; nlinarith)
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  let D := (k+1)*(k+1)
  let b := ((k:ℝ)+1)*r
  have hd : 0 < a*(1+r)-b := sub_pos.mpr ((div_lt_iff₀ h1).mp ha)
  have ev : ∀ᶠ n : ℕ in atTop, (D:ℝ) < (n:ℝ)^(a*(1+r)-b) :=
    (tendsto_rpow_atTop hd |>.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  have ev' : ∀ᶠ n : ℕ in atTop, (r-s)⁻¹ ≤ log ((n:ℝ)^a) :=
    (Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop ha0).comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop _)
  obtain ⟨n,hs,hbig,hn,hlog⟩ :=
    ((supply D a ha0 hb).and (ev.and ((eventually_ge_atTop 2).and ev'))).exists
  obtain ⟨m,hm,P,hP,hp⟩ := hs
  have hn0 : (0:ℝ) < n := by positivity
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨A,hA,hsize,hfac⟩ := grid_positive k m hk P (fun p h => (hp p h).1)
    (by rw [hP]; unfold D; rw [mul_assoc])
  have hh := large_local hsr hh hu A P hA (fun t ht => (hfac t ht).1)
    (fun p h => hlog.trans (log_le_log (by positivity)
      (hm.trans (by exact_mod_cast (hp p h).2.1))))
  have lo : (∑ _t ∈ A, ((n:ℝ)^(k+1))^(-r)) ≤ ∑ t ∈ A, (t:ℝ)^(-r) := by
    apply sum_le_sum
    intro t ht
    obtain ⟨hsub,he,hsz⟩ := hfac t ht
    have ht0 := hA.1 t ht
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hr)
    have hprod : t ≤ n^(k+1) := calc
      t = _ := he
      _ ≤ ∏ _p ∈ t.primeFactors, n := Finset.prod_le_prod (fun p h => (hp p (hsub h)).2.2)
      _ = _ := by rw [prod_const,hsz]
    exact_mod_cast hprod
  have up : (∑ p ∈ P, (p:ℝ)^(-r)) ≤ ∑ _p ∈ P, (m:ℝ)^(-r) := by
    apply sum_le_sum
    intro p h
    exact Real.rpow_le_rpow_of_nonpos hm0 (by exact_mod_cast (hp p h).2.1) (neg_nonpos.mpr hr)
  have hu' := lo.trans (hh.trans up)
  rw [sum_const,sum_const,hP,hsize,nsmul_eq_mul,nsmul_eq_mul, Nat.cast_mul,Nat.cast_mul,
    Real.rpow_neg (by positivity),Real.rpow_neg hm0.le,
    ← Real.rpow_natCast_mul hn0.le,Nat.cast_add,Nat.cast_one] at hu'
  rw [Real.rpow_sub hn0] at hbig
  have hlim := (lt_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^b)).mp hbig
  rw [Real.rpow_mul hn0.le a (1+r)] at hlim
  have contra := hlim.trans_le (Real.rpow_le_rpow (by positivity) hm h1.le)
  rw [Real.rpow_add hm0,Real.rpow_one] at contra
  change (m:ℝ)*m*((n:ℝ)^b)⁻¹ ≤ (D:ℝ)*m*((m:ℝ)^r)⁻¹ at hu'
  field_simp at hu'
  nlinarith [mul_lt_mul_of_pos_left contra hm0]


theorem shifted_strong_iff {k : ℕ} (hk : 2 ≤ k) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (∀ A, Strong k A → ShiftedDominates A s h) ↔ (k:ℝ)⁻¹ ≤ s :=
  ⟨shifted_required (by omega) hh, fun hs _ ha => shifted_cutoff hk ha.ordinary hh hs⟩

theorem shifted_ordinary_iff {k : ℕ} (hk : 2 ≤ k) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (∀ A, Primitive k A → ShiftedDominates A s h) ↔ (k:ℝ)⁻¹ ≤ s :=
  ⟨fun hu => (shifted_strong_iff hk s hh).mp (fun A hA => hu A hA.ordinary),
   fun hs _ ha => shifted_cutoff hk ha hh hs⟩

theorem shifted_one_fails {s h : ℝ} (hs : s < 1) (hh : 0 ≤ h) :
    ∃ A, Strong 1 A ∧ ¬ShiftedDominates A s h := by
  by_contra! H
  exact hs.not_ge (by simpa using shifted_required (k := 1) le_rfl hh H)

end KPrim
