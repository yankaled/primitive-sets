import KGrid
open Filter Finset Real Asymptotics
namespace KPrim
set_option maxHeartbeats 4000000
lemma supply (D : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (n:ℝ)^a ≤ (m:ℝ) ∧
      ∃ P : Finset ℕ, #P = D*m ∧ ∀ p ∈ P, p.Prime ∧ m ≤ p ∧ p ≤ n := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (sub_pos.mpr ha1)).def
    (show 0 < log 2 / (2*(D:ℝ)+4) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 2] with n hn hn2
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have h1 : (1:ℝ) < n := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have ht := log_pos h1
  simp only [Real.norm_eq_abs,abs_of_pos ht,abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at hn
  have hlow := Chebyshev.pi_ge n
  rw [div_le_iff₀ ht] at hlow
  have hn' : (2*(D:ℝ)+4)*(n:ℝ)^a*log n ≤ n*log 2 := by
    have h2 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (2*(D:ℝ)+4)*(n:ℝ)^a by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [show (2*(D:ℝ)+4)*(n:ℝ)^a*(log 2/(2*(D:ℝ)+4)*(n:ℝ)^(1-a)) =
      ((n:ℝ)^a*(n:ℝ)^(1-a))*log 2 by field_simp]
    rw [← Real.rpow_add hn0,show a+(1-a)=1 by ring,Real.rpow_one]
  have hlog : log ((n:ℝ)+1) ≤ 2*log n := by
    rw [two_mul,← log_mul hn0.ne' hn0.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  let m := ⌊(n:ℝ)^a⌋₊ + 1
  have hna := Real.one_le_rpow h1.le ha.le
  have hm : (m:ℝ) ≤ 2*(n:ℝ)^a := by
    unfold m; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^a)]
  have hcount : (D+1)*m ≤ n.primeCounting := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ D+1 by positivity)) ht.le
    have hgoal : ((D:ℝ)+1)*m ≤ (n.primeCounting:ℝ) := by
      apply le_of_mul_le_mul_right _ ht
      linarith [mul_le_mul_of_nonneg_right hna ht.le]
    exact_mod_cast hgoal
  have hsz : D*m ≤ #(n.primesLE \ range m) := by
    rw [Nat.add_mul,one_mul,← Nat.primesLE_card_eq_primeCounting] at hcount
    have hh := le_card_sdiff (range m) n.primesLE
    rw [card_range] at hh
    omega
  let T := n.primesLE \ range m
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (D*m)) ≤ Fintype.card T by simpa using hsz)
  let g := fun i => (f i).val
  refine ⟨m,by unfold m; push_cast; exact (Nat.lt_floor_add_one _).le,univ.image g,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective g from fun i j h => f.injective (Subtype.ext h))]
    simp
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  have hmem : g i ∈ n.primesLE \ range m := (f i).property
  obtain ⟨hP,hnm⟩ := mem_sdiff.mp hmem
  exact ⟨(Nat.mem_primesLE.mp hP).2, le_of_not_gt (fun h => hnm (mem_range.mpr h)),(Nat.mem_primesLE.mp hP).1⟩
lemma extend {k : ℕ} {A : Finset ℕ} (ha : Strong k ↑A) (p : ℕ) (hp : p.Prime)
    (hn : ∀ a ∈ A, ¬ p ∣ a) : Strong k ↑(insert p A : Finset ℕ) := by
  constructor
  · intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact hp.one_lt
    exact ha.1 _ h
  intro t ht B hb hc hd
  rcases mem_insert.mp ht with rfl | h
  · clear hc
    induction B using Multiset.induction_on with
    | empty => exact hp.not_dvd_one (by simpa using hd)
    | cons b B ih =>
      have hx := hb b (by simp)
      rw [Multiset.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with he | he
      · exact hn b ((mem_insert.mp hx.1).resolve_left hx.2) he
      exact ih he (fun x hx => hb x (by simp [hx]))
  · have co := (hp.coprime_iff_not_dvd.mpr (hn t h)).symm
    apply ha.2 t h (B.filter (· ≠ p))
    · intro b hm
      obtain ⟨hm,hne⟩ := Multiset.mem_filter.mp hm
      exact ⟨(mem_insert.mp (hb b hm).1).resolve_left hne,(hb b hm).2⟩
    · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hc
    · clear hb hc
      have aux : ∀ C : Multiset ℕ, ∃ j : ℕ, C.prod = p^j * (C.filter (· ≠ p)).prod := by
        intro C
        induction C using Multiset.induction_on with
        | empty => exact ⟨0,by simp⟩
        | cons b C ih =>
          obtain ⟨j,hj⟩ := ih
          by_cases he : b = p
          · subst b
            exact ⟨j+1,by simp [hj,pow_succ]; ring⟩
          · exact ⟨j,by simp [he,hj]; ring⟩
      obtain ⟨j,hj⟩ := aux B
      rw [hj] at hd
      exact (co.pow_right j).dvd_of_dvd_mul_left hd

lemma local_bound {k : ℕ} {r : ℝ} (hu : ∀ A, Strong k A → Dominates A r)
    (A P : Finset ℕ) (ha : Strong k ↑A) (hs : ∀ t ∈ A, t.primeFactors ⊆ P) :
    ∑ t ∈ A, (t:ℝ)^(-r) ≤ ∑ p ∈ P, (p:ℝ)^(-r) := by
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
  have h := hu _ (he R (Subset.refl _)) x hx
  rw [eq,sum_union hdis] at h
  apply le_of_add_le_add_left (h.trans ?_)
  have hd : Disjoint R P := disjoint_left.mpr fun p hp => (hq p hp).2
  rw [← sum_union hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  by_cases hpp : p ∈ P
  · exact mem_union_right _ hpp
  exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hpp⟩)

theorem sharp {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ A, Strong k A → Dominates A r) : (k:ℝ)⁻¹ ≤ r := by
  by_contra! hlt
  have hk0 : (0:ℝ) < k := by positivity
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
  obtain ⟨n,hs,hbig,hn⟩ := ((supply D a ha0 hb).and (ev.and (eventually_ge_atTop 2))).exists
  obtain ⟨m,hm,P,hP,hp⟩ := hs
  have hn0 : (0:ℝ) < n := by positivity
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨A,hA,hsize,hfac⟩ := grid k m hk P (fun p h => (hp p h).1)
    (by rw [hP]; unfold D; rw [mul_assoc])
  have hh := local_bound hu A P hA (fun t ht => (hfac t ht).1)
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

theorem strong_iff {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    (∀ A, Strong k A → Dominates A r) ↔ (k:ℝ)⁻¹ ≤ r := by
  refine ⟨fun hu => ?_,fun hr _ h => strong_cutoff hk h hr⟩
  apply sharp hk _ hu
  by_contra! h
  have hs : Strong k ↑({4} : Finset ℕ) := by
    constructor
    · simp
    intro t ht B hb _ hd
    simp only [coe_singleton, Set.mem_singleton_iff] at ht hb
    subst t
    have he : B = 0 := by
      by_contra hn
      obtain ⟨b,hb'⟩ := Multiset.exists_mem_of_ne_zero hn
      exact (hb b hb').2 (hb b hb').1
    subst B
    norm_num at hd
  have H := local_bound hu {4} {2} hs (by
    intro t ht
    rw [mem_singleton.mp ht]
    rw [show (4:ℕ) = 2*2 by rfl,Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,union_idempotent])
  simp only [sum_singleton] at H
  exact (Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ ↑(2:ℕ))
    (by norm_num : ((2:ℕ):ℝ) < ↑(4:ℕ)) (neg_pos.mpr h)).not_ge H

theorem ordinary_iff {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    (∀ A, Primitive k A → Dominates A r) ↔ (k:ℝ)⁻¹ ≤ r :=
  ⟨fun hu => (strong_iff hk r).mp (fun A h => hu A h.ordinary),
   fun hr _ h => real_cutoff hk h hr⟩

noncomputable def tau (k : ℕ) := sInf {r : ℝ | ∀ A, Primitive k A → Dominates A r}
noncomputable def tauStrong (k : ℕ) := sInf {r : ℝ | ∀ A, Strong k A → Dominates A r}

theorem critical_exponents (k : ℕ) (hk : 2 ≤ k) :
    tau k = 1 / (k:ℝ) ∧ tauStrong k = 1 / (k:ℝ) := by
  have e : {r : ℝ | ∀ A, Primitive k A → Dominates A r} = Set.Ici (k:ℝ)⁻¹ :=
    Set.ext fun r => ordinary_iff hk r
  have f : {r : ℝ | ∀ A, Strong k A → Dominates A r} = Set.Ici (k:ℝ)⁻¹ :=
    Set.ext fun r => strong_iff hk r
  simp [tau,tauStrong,e,f]

#check critical_exponents
#print axioms critical_exponents
end KPrim
