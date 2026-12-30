module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- The inverse-square-root inequality for finite 2-primitive sets.
   Originally developed with Lean 4.34.1 and mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. -/
open Finset Real
noncomputable section
namespace TwoPrimitive

structure Valid (T : Finset ℕ) : Prop where
  large : ∀ t ∈ T, 1 < t
  single : ∀ t ∈ T, ∀ u ∈ T, t ∣ u → t = u
  pair : ∀ t ∈ T, ∀ u ∈ T, ∀ v ∈ T, t ≠ u → t ≠ v → u ≠ v → ¬ t ∣ u * v

def Private (T : Finset ℕ) (t d : ℕ) : Prop :=
  1 < d ∧ d ∣ t ∧ ∀ v ∈ T, d ∣ v → v = t

def Ordinary (T : Finset ℕ) (t : ℕ) : Prop :=
  ∀ u ∈ T, t ≠ u → ¬ t ∣ u * u

def residual (t u : ℕ) := t / t.gcd u

def Label (T : Finset ℕ) (t d : ℕ) : Prop :=
  (Ordinary T t ∧ Private T t d ∧ ∀ e, Private T t e → d ≤ e) ∨
  (∃ u ∈ T, t ≠ u ∧ t ∣ u * u ∧ d = residual t u)

variable {T : Finset ℕ} {t u v a b d : ℕ}

lemma labels_exist (H : Valid T) (t : ℕ) (ht : t ∈ T) : ∃ d, Label T t d := by
  classical
  by_cases h : Ordinary T t
  · have he : ∃ d, Private T t d := ⟨t, H.large t ht, dvd_refl _, fun v hv htv =>
      (H.single t ht v hv htv).symm⟩
    exact ⟨Nat.find he, Or.inl ⟨h, Nat.find_spec he, fun _ h' => Nat.find_min' he h'⟩⟩
  · unfold Ordinary at h
    push Not at h
    obtain ⟨u, hu, hne, hdiv⟩ := h
    exact ⟨_, Or.inr ⟨u, hu, hne, hdiv, rfl⟩⟩

lemma other_holder (_ht : t ∈ T) (h : ¬ Private T t d) (hd : 1 < d) (hdt : d ∣ t) :
    ∃ v ∈ T, v ≠ t ∧ d ∣ v := by
  by_contra! hn
  exact h ⟨hd, hdt, fun v hv hdiv => by
    by_contra hne
    exact hn v hv hne hdiv⟩

lemma private_bound (H : Valid T) (ht : t ∈ T) (ho : Ordinary T t)
    (hp : Private T t d) (hmin : ∀ e, Private T t e → d ≤ e)
    (q : ℕ) (hq : 1 < q) (hqd : q ∣ d) : d * d ≤ q * t := by
  obtain ⟨x, rfl⟩ := hqd
  obtain ⟨r, hr⟩ := hp.2.1
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hp; have := hp.1; omega)
  have hrp : 0 < r := by
    have := H.large t ht
    by_contra! h
    rw [show r = 0 by omega, mul_zero] at hr
    omega
  have hy : q * x ≤ q * r := by
    by_contra! hy
    have hxr : r < x := Nat.lt_of_mul_lt_mul_left hy
    have hxt : x ∣ t := ⟨q * r, by rw [hr]; ring⟩
    have hyt : q * r ∣ t := ⟨x, by rw [hr]; ring⟩
    have hxs : x < q * x := by nlinarith
    obtain ⟨u, hu, hut, hxu⟩ := other_holder ht (fun h => hxs.not_ge (hmin _ h))
      (by omega) hxt
    obtain ⟨v, hv, hvt, hyv⟩ := other_holder ht (fun h => hy.not_ge (hmin _ h))
      (by nlinarith) hyt
    have hc : t ∣ u * v := by
      rw [show t = x * (q * r) by rw [hr]; ring]
      exact mul_dvd_mul hxu hyv
    by_cases h : u = v
    · subst v; exact ho u hu hut.symm hc
    · exact H.pair t ht u hu v hv hut.symm hvt.symm h hc
  rw [hr, show q * (q * x * r) = q * x * (q * r) by ring]
  exact Nat.mul_le_mul_left _ hy


lemma gcd_eq_left_mul (t u : ℕ) : t.gcd u * residual t u = t :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left t u)

lemma gcd_eq_right_mul (t u : ℕ) : t.gcd u * residual u t = u := by
  rw [Nat.gcd_comm]
  exact gcd_eq_left_mul u t

lemma residual_large (H : Valid T) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u) :
    1 < residual t u := by
  have h := gcd_eq_left_mul t u
  have ht' := H.large t ht
  by_contra! hs
  rcases Nat.eq_zero_or_pos (residual t u) with hz | hz
  · rw [hz, mul_zero] at h; omega
  · rw [show residual t u = 1 by omega, mul_one] at h
    exact hne (H.single t ht u hu (h ▸ Nat.gcd_dvd_right t u))

lemma res_cop (H : Valid T) (ht : t ∈ T) (u : ℕ) :
    Nat.Coprime (residual t u) (residual u t) := by
  unfold residual
  rw [Nat.gcd_comm u t]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by have := H.large t ht; omega))

lemma res_dvd (t u : ℕ) : residual t u ∣ t := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

lemma res_cover (hd : residual t u ∣ v) : t ∣ u * v := by
  have hh := mul_dvd_mul (Nat.gcd_dvd_right t u) hd
  rwa [gcd_eq_left_mul] at hh

lemma holder (H : Valid T) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u)
    (hv : v ∈ T) (hd : residual t u ∣ v) : v = t ∨ v = u := by
  by_cases h : v = t
  · exact Or.inl h
  right
  by_contra h'
  exact H.pair t ht u hu v hv hne (Ne.symm h) (Ne.symm h') (res_cover hd)

lemma res_sq (H : Valid T) (ht : t ∈ T) (hs : t ∣ u * u) : residual t u ∣ t.gcd u := by
  have gp : 0 < t.gcd u := Nat.gcd_pos_of_pos_left _ (by have := H.large t ht; omega)
  apply (res_cop H ht u).dvd_of_dvd_mul_right
  apply (res_cop H ht u).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left gp
  rw [gcd_eq_left_mul, gcd_eq_right_mul, ← mul_assoc, mul_comm (t.gcd u) u,
      mul_assoc, gcd_eq_right_mul]
  exact hs

lemma label_info (H : Valid T) (ht : t ∈ T) (hl : Label T t d) : 1 < d ∧ d ∣ t := by
  rcases hl with ⟨_,hp,_⟩ | ⟨u,hu,hne,_,rfl⟩
  · exact ⟨hp.1, hp.2.1⟩
  · exact ⟨residual_large H ht hu hne, res_dvd t u⟩

lemma labels_inj {e : ℕ} (H : Valid T) (ht : t ∈ T) (hv : v ∈ T)
    (h : Label T t d) (h' : Label T v e) (he : d = e) : t = v := by
  have hdt := (label_info H ht h).2
  have hev := (label_info H hv h').2
  subst e
  rcases h with ⟨_,hp,_⟩ | ⟨u,hu,hne,_,rfl⟩
  · exact (hp.2.2 v hv hev).symm
  rcases holder H ht hu hne hv hev with hvt | rfl
  · exact hvt.symm
  rcases h' with ⟨_,hp,_⟩ | ⟨w,hw,hvw,hs,he⟩
  · exact hp.2.2 t ht hdt
  have hdw := (res_sq H hv hs).trans (Nat.gcd_dvd_right v w)
  rw [← he] at hdw
  rcases holder H ht hv hne hw hdw with rfl | heq
  · exact False.elim ((residual_large H ht hv hne).ne'
      ((res_cop H ht v).eq_one_of_dvd (dvd_of_eq he)))
  · exact False.elim (hvw heq.symm)

lemma private_res (H : Valid T) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u)
    (ho : Ordinary T u) : Private T u (residual u t) := by
  refine ⟨residual_large H hu ht hne.symm, res_dvd u t, ?_⟩
  intro v hv hd
  rcases holder H hu ht hne.symm hv hd with he | he
  · exact he
  · subst v; exact (ho t ht hne.symm (res_cover hd)).elim


lemma comparable (H : Valid T) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u)
    (hl : Label T u d) (hd : residual t u ∣ d) :
    Private T u d ∧ 2 * residual t u ≤ residual u t := by
  rcases hl with ⟨ho,hp,hmin⟩ | ⟨w,hw,huw,hs,rfl⟩
  · refine ⟨hp, le_trans ?_ (hmin _ (private_res H ht hu hne ho))⟩
    obtain ⟨k,hk⟩ := hd
    have hk2 : 2 ≤ k := by
      have hdp := hp.1
      have hneq : d ≠ residual t u := fun he => hne (hp.2.2 t ht (he.symm ▸ res_dvd t u))
      by_contra! h
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [mul_zero] at hk; omega
      · rw [mul_one] at hk; contradiction
    rw [hk, mul_comm 2]
    exact Nat.mul_le_mul_left _ hk2
  · have hdw := hd.trans ((res_sq H hu hs).trans (Nat.gcd_dvd_right u w))
    rcases holder H ht hu hne hw hdw with rfl | he
    · exact False.elim ((residual_large H ht hu hne).ne'
        ((res_cop H ht u).eq_one_of_dvd hd))
    · exact False.elim (huw he.symm)

lemma no_extra_two (H : Valid T) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u)
    (hl : Label T u d) (hd : residual t u ∣ d)
    (hc : d.maxPrimeFac = 2) : False := by
  have hp := (comparable H ht hu hne hl hd).1
  have hd0 := hp.1
  have hcop : Nat.Coprime d (residual u t) := by
    apply Nat.coprime_of_dvd
    intro k hk hkd hkb
    have h2 : ∀ q : ℕ, q.Prime → q ∣ d → q = 2 := by
      intro q hq hqd
      have := Nat.le_maxPrimeFac (by omega : d ≠ 0) hq hqd
      have := hq.two_le
      omega
    have hm := (Nat.minFac_prime (residual_large H ht hu hne).ne')
    have hmk := h2 _ hm ((Nat.minFac_dvd _).trans hd)
    have hka : k ∣ residual t u := by
      rw [h2 _ hk hkd, ← hmk]; exact Nat.minFac_dvd _
    exact hk.ne_one (Nat.eq_one_of_dvd_coprimes (res_cop H ht u) hka hkb)
  have hdg := hcop.dvd_of_dvd_mul_right (show d ∣ t.gcd u * residual u t by
    rw [gcd_eq_right_mul]; exact hp.2.1)
  exact hne (hp.2.2 t ht (hdg.trans (Nat.gcd_dvd_left t u)))

def weight (n : ℕ) : ℝ := 1 / √(n : ℝ)
def cap (q : ℕ) : ℝ := max 2 (√(q : ℝ))

lemma weight_le {n d : ℕ} (hn : 1 < n) (hd : 1 < d) (c : ℝ) (hc : 0 < c)
    (h : (d : ℝ)^2 ≤ c^2 * (n : ℝ)) : weight n ≤ c / d := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  unfold weight
  rw [div_le_div_iff₀ (by positivity) hd', one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn'.le]
  exact h

lemma square_small (H : Valid T) (ht : t ∈ T) (hu : u ∈ T)
    (hne : t ≠ u) (hs : t ∣ u * u) :
    weight t ≤ 1 / (residual t u : ℝ) := by
  have h : residual t u * residual t u ≤ t := by
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left u (by have := H.large t ht; omega))
      (res_sq H ht hs)
    exact (Nat.mul_le_mul_right _ this).trans_eq (gcd_eq_left_mul t u)
  apply weight_le (H.large t ht) (residual_large H ht hu hne) _ one_pos
  rw [one_pow, one_mul, pow_two]
  exact_mod_cast h

lemma square_extra (H : Valid T) (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u)
    (hs : t ∣ u * u) (hl : Label T u d) (hd : residual t u ∣ d) :
    weight u ≤ (5 / 7 : ℝ) / (residual t u : ℝ) := by
  have h1 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left u (by have := H.large t ht; omega))
    (res_sq H ht hs)
  have h2 := (comparable H ht hu hne hl hd).2
  have hb : 2 * residual t u * residual t u ≤ u := by
    rw [mul_comm (2 * _)]
    exact (Nat.mul_le_mul h1 h2).trans_eq (gcd_eq_right_mul t u)
  apply weight_le (H.large u hu) (residual_large H ht hu hne) _ (by norm_num)
  have h : 2 * (residual t u : ℝ) * (residual t u : ℝ) ≤ (u : ℝ) := by exact_mod_cast hb
  nlinarith [sq_nonneg (residual t u : ℝ)]


lemma wt_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

lemma one_term {K : Finset ℕ} (h : ∀ v ∈ K, v = t) :
    ∑ v ∈ K, weight v ≤ weight t := by
  have hh : K ⊆ {t} := fun v hv => mem_singleton.mpr (h v hv)
  simpa using sum_le_sum_of_subset_of_nonneg hh (fun v _ _ => wt_nonneg v)

lemma sqrt_div_self (p : ℕ) (hp : 1 < p) : √(p : ℝ) / p = weight p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  unfold weight
  rw [div_eq_div_iff (by positivity) (by positivity), Real.mul_self_sqrt hp'.le, one_mul]

lemma block_bound (H : Valid T) {L : ℕ → ℕ} (hL : ∀ i ∈ T, Label T i (L i))
    (ht : t ∈ T) {K : Finset ℕ} (hK : K ⊆ T)
    (hd : ∀ i ∈ K, L t ∣ L i) (hc : ∀ i ∈ K, (L i).maxPrimeFac = (L t).maxPrimeFac) :
    (∀ q, 1 < q → q ∣ L t → ∑ i ∈ K, weight i ≤ cap q / L t) ∧
    ((L t).Prime → (∑ i ∈ K, weight i ≤ weight (L t)) ∧
     ((∑ i ∈ K, weight i) = weight (L t) → ∀ i ∈ K, i = L t)) := by
  have hdiv : ∀ i ∈ K, L t ∣ i :=
    fun i hi => (hd i hi).trans (label_info H (hK hi) (hL i (hK hi))).2
  have hl := (label_info H ht (hL t ht)).1
  have hl' : 0 < (L t : ℝ) := by exact_mod_cast (by omega : 0 < L t)
  rcases hL t ht with ⟨ho, hp, hmin⟩ | ⟨u,hu,hne,hs,he⟩
  · have hall : ∀ i ∈ K, i = t := fun i hi => hp.2.2 i (hK hi) (hdiv i hi)
    have small := one_term hall
    have base : ∀ q : ℕ, 1 < q → q ∣ L t → ∑ i ∈ K, weight i ≤ √(q : ℝ) / L t := by
      intro q hq hqd
      have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      refine small.trans (weight_le (H.large t ht) hl _ (by positivity) ?_)
      rw [Real.sq_sqrt hq'.le, pow_two]
      exact_mod_cast private_bound H ht ho hp hmin q hq hqd
    constructor
    · exact fun q hq hqd => (base q hq hqd).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hl'.le)
    · intro _
      have hb := base (L t) hl (dvd_refl _)
      rw [sqrt_div_self _ hl] at hb
      refine ⟨hb, ?_⟩
      intro he i hi
      rw [hall i hi]
      have h1 := H.large t ht
      have h2 := Nat.le_of_dvd (by omega : 0 < t) hp.2.1
      by_contra hx
      have hx' : (L t : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : L t < t)
      have h3 : weight t < weight (L t) :=
        one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt hl'.le hx')
      exact (small.trans_lt h3).ne he
  · have ha := square_small H ht hu hne hs
    rw [← he] at ha
    have hsupp : ∀ i ∈ K, i = t ∨ i = u := by
      intro i hi
      apply holder H ht hu hne (hK hi)
      rw [← he]; exact hdiv i hi
    have hbase : (∑ i ∈ K, weight i) ≤ (12/7 : ℝ) / L t := by
      by_cases hm : u ∈ K
      · have hsub : K ⊆ {t,u} := fun i hi => by simpa using hsupp i hi
        have hb := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => wt_nonneg i)
        rw [sum_pair hne] at hb
        have hh := square_extra H ht hu hne hs (hL u hu) (he ▸ hd u hm)
        rw [← he] at hh
        refine hb.trans ((add_le_add ha hh).trans ?_)
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hl'.le
      · refine (one_term (t := t) ?_).trans (ha.trans
          (div_le_div_of_nonneg_right (by norm_num) hl'.le))
        exact fun i hi => (hsupp i hi).resolve_right (fun h => hm (h ▸ hi))
    constructor
    · intro q _ _
      exact hbase.trans (div_le_div_of_nonneg_right
        (le_trans (by norm_num : (12/7 : ℝ) ≤ 2) (le_max_left _ _)) hl'.le)
    · intro hprime
      suffices hslt : (∑ i ∈ K, weight i) < weight (L t) from
        ⟨hslt.le, fun heq => (hslt.ne heq).elim⟩
      rw [← sqrt_div_self _ hl]
      by_cases htwo : L t = 2
      · have hn : u ∉ K := by
          intro hm
          exact no_extra_two H ht hu hne (hL u hu) (he ▸ hd u hm)
            ((hc u hm).trans (hprime.maxPrimeFac_eq_self.trans htwo))
        have honly : ∀ i ∈ K, i = t :=
          fun i hi => (hsupp i hi).resolve_right (fun h => hn (h ▸ hi))
        apply ((one_term honly).trans ha).trans_lt
        apply div_lt_div_of_pos_right _ hl'
        have hx : 1 < (L t : ℝ) := by exact_mod_cast hl
        nlinarith [Real.sq_sqrt hl'.le, Real.sqrt_nonneg (L t : ℝ)]
      · refine hbase.trans_lt (div_lt_div_of_pos_right ?_ hl')
        have hx : 3 ≤ (L t : ℝ) := by exact_mod_cast (by omega : 3 ≤ L t)
        nlinarith [Real.sq_sqrt hl'.le, Real.sqrt_nonneg (L t : ℝ)]


/-- A weighted antichain bound, indexed to allow arbitrary charges below the cap.
    The auxiliary counter bounds the sum of the prime bound and the size bound. -/
lemma anti (fuel p M : ℕ) (S : Finset ℕ) (e : ℕ → ℕ) (z : ℕ → ℝ)
    (hf : p + M ≤ fuel) (hp : 1 < p)
    (he : ∀ i ∈ S, 1 < e i ∧ e i ≤ M)
    (hsm : ∀ i ∈ S, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ p)
    (hac : ∀ i ∈ S, ∀ j ∈ S, e i ∣ e j → i = j)
    (hz : ∀ i ∈ S, ∀ q : ℕ, 1 < q → q ∣ e i → z i ≤ cap q / e i) :
    (∑ i ∈ S, z i) < √(p : ℝ) ∧ (p = 2 → (∑ i ∈ S, z i) ≤ 1) := by
  induction fuel generalizing p M S e z with
  | zero => omega
  | succ k ih =>
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    by_cases hpr : p.Prime
    case neg =>
      have h2 : p ≠ 2 := fun h => hpr (h ▸ Nat.prime_two)
      have hsm' : ∀ i ∈ S, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ p - 1 := by
        intro i hi q hq hqd
        have := hsm i hi q hq hqd
        have hn : q ≠ p := fun h => hpr (h ▸ hq)
        omega
      have h := (ih (p-1) M S e z (by omega) (by omega) he hsm' hac hz).1
      exact ⟨h.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)), fun h => (h2 h).elim⟩
    let A := S.filter fun i => p ∣ e i
    let B := S.filter fun i => ¬ p ∣ e i
    have hA : (∑ i ∈ A, z i) ≤ cap p / p := by
      by_cases ha : ∃ i ∈ A, e i = p
      · obtain ⟨i,hi,hei⟩ := ha
        have hAs : A = {i} := by
          ext j
          simp only [mem_singleton]
          constructor
          · intro hj
            symm
            apply hac i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
            rw [hei]; exact (mem_filter.mp hj).2
          · rintro rfl; exact hi
        rw [hAs, sum_singleton]
        simpa only [hei] using hz i (mem_filter.mp hi).1 p hp (dvd_of_eq hei.symm)
      · have hf' : p + (M-1) ≤ k ∨ A = ∅ := by
          by_cases hm : M = 0
          · right; apply eq_empty_iff_forall_notMem.mpr
            intro i hi
            have := he i (mem_filter.mp hi).1
            omega
          · left; omega
        rcases hf' with hf' | hem
        case inr =>
          rw [hem, sum_empty]
          exact div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_left _ _)) hp'.le
        let f := fun i => e i / p
        have hmul : ∀ i ∈ A, p * f i = e i :=
          fun i hi => Nat.mul_div_cancel' (mem_filter.mp hi).2
        have hlt : ∀ i ∈ A, 1 < f i ∧ f i ≤ M-1 := by
          intro i hi
          have h1 := he i (mem_filter.mp hi).1
          have h2 := hmul i hi
          have h3 : e i ≠ p := fun h => ha ⟨i,hi,h⟩
          have h4 : 0 < f i := by
            by_contra! h
            rw [show f i = 0 by omega, mul_zero] at h2
            omega
          have h5 : f i ≠ 1 := by
            intro h
            rw [h, mul_one] at h2
            exact h3 h2.symm
          have h6 : f i < e i := by nlinarith
          omega
        have hsmall : ∀ i ∈ A, ∀ q : ℕ, q.Prime → q ∣ f i → q ≤ p := by
          intro i hi q hq hqd
          apply hsm i (mem_filter.mp hi).1 q hq
          rw [← hmul i hi]; exact dvd_mul_of_dvd_right hqd _
        have hd : ∀ i ∈ A, ∀ j ∈ A, f i ∣ f j → i = j := by
          intro i hi j hj hd
          apply hac i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
          rw [← hmul i hi, ← hmul j hj]
          exact mul_dvd_mul (dvd_refl p) hd
        have hz' : ∀ i ∈ A, ∀ q : ℕ, 1 < q → q ∣ f i → (p : ℝ) * z i ≤ cap q / f i := by
          intro i hi q hq hqd
          have hb := hz i (mem_filter.mp hi).1 q hq
            (by rw [← hmul i hi]; exact dvd_mul_of_dvd_right hqd _)
          have hfi : (0 : ℝ) < f i := by
            exact_mod_cast (show 0 < f i by have := hlt i hi; omega)
          rw [← hmul i hi, Nat.cast_mul, le_div_iff₀ (by positivity)] at hb
          rw [le_div_iff₀ hfi, mul_comm (p : ℝ), mul_assoc]
          exact hb
        have h := (ih p (M-1) A f (fun i => (p : ℝ) * z i) hf' hp hlt hsmall hd hz').1
        rw [← Finset.mul_sum] at h
        rw [le_div_iff₀ hp', mul_comm]
        exact h.le.trans (le_max_right _ _)
    have hsum : (∑ i ∈ S, z i) = (∑ i ∈ A, z i) + ∑ i ∈ B, z i :=
      (sum_filter_add_sum_filter_not S (fun i => p ∣ e i) z).symm
    rw [hsum]
    by_cases h2 : p = 2
    · have hb : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi',hn⟩ := mem_filter.mp hi
        have hq := Nat.minFac_prime (he i hi').1.ne'
        have hq' := hsm i hi' _ hq (Nat.minFac_dvd _)
        have := hq.two_le
        exact hn (by rw [show p = (e i).minFac by omega]; exact Nat.minFac_dvd _)
      rw [hb, sum_empty, add_zero]
      have hcap : cap p / p ≤ 1 := by
        rw [h2]; unfold cap; norm_num
      have h1 := hA.trans hcap
      refine ⟨h1.trans_lt ?_, fun _ => h1⟩
      have ht : (p : ℝ) = 2 := by exact_mod_cast h2
      nlinarith [Real.sq_sqrt hp'.le, Real.sqrt_nonneg (p : ℝ)]
    refine ⟨?_, fun h => (h2 h).elim⟩
    have hb' : B ⊆ S := filter_subset _ _
    have hsub : ∀ i ∈ B, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ max 2 (p-2) := by
      intro i hi q hq hd
      have hl := hsm i (hb' hi) q hq hd
      have hne : q ≠ p := fun heq => (mem_filter.mp hi).2 (heq ▸ hd)
      by_cases hq2 : q = 2
      · omega
      obtain ⟨j,hj⟩ := hq.odd_of_ne_two hq2
      obtain ⟨l,hl'⟩ := hpr.odd_of_ne_two h2
      omega
    have hh := ih (max 2 (p-2)) M B e z (by omega) (by omega)
      (fun i hi => he i (hb' hi)) hsub
      (fun i hi j hj => hac i (hb' hi) j (hb' hj))
      (fun i hi => hz i (hb' hi))
    by_cases h3 : p = 3
    · have hb := hh.2 (by omega)
      have ht : (p : ℝ) = 3 := by exact_mod_cast h3
      have hs := Real.sq_sqrt hp'.le
      have hn := Real.sqrt_nonneg (p : ℝ)
      have hcap : cap p = 2 := max_eq_left (by nlinarith)
      rw [hcap, ht] at hA
      have hw : (5/3:ℝ) < √(p : ℝ) := by nlinarith
      linarith
    · have hp4 : 4 ≤ p := by omega
      have h4 : 4 ≤ (p : ℝ) := by exact_mod_cast hp4
      have hsq := Real.sq_sqrt hp'.le
      have hs0 := Real.sqrt_nonneg (p : ℝ)
      have hs2 : 2 ≤ √(p : ℝ) := by nlinarith
      have hcap : cap p = √(p : ℝ) := max_eq_right hs2
      rw [hcap, sqrt_div_self _ hp] at hA
      have hb := hh.1
      rw [max_eq_right (by omega : 2 ≤ p-2), Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at hb
      have hr : 1 + √((p : ℝ)-2) * √(p : ℝ) < (p : ℝ) := by
        have hsq' := Real.sq_sqrt (by linarith : 0 ≤ (p : ℝ)-2)
        have hx : (√((p : ℝ)-2) * √(p : ℝ)) ^ 2 = ((p : ℝ)-2) * p := by
          rw [mul_pow,hsq,hsq']
        nlinarith [sq_nonneg (√((p : ℝ)-2) * √(p : ℝ) - ((p : ℝ)-1))]
      have hw : weight p + √((p : ℝ)-2) < √(p : ℝ) := by
        unfold weight
        rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity), sub_mul, Real.mul_self_sqrt hp'.le]
        linarith
      exact (add_lt_add_of_le_of_lt hA hb).trans hw


/-- Keep only the labels minimal under divisibility. -/
lemma cover {S : Finset ℕ} {L : ℕ → ℕ}
    (hpos : ∀ i ∈ S, 0 < L i) (hinj : ∀ i ∈ S, ∀ j ∈ S, L i = L j → i = j) :
    ∃ D : Finset ℕ, D ⊆ S ∧
      (∀ i ∈ D, ∀ j ∈ D, L i ∣ L j → i = j) ∧
      (∑ i ∈ S, weight i) ≤ ∑ j ∈ D, ∑ i ∈ S with L j ∣ L i, weight i := by
  classical
  let D := S.filter fun i => ∀ j ∈ S, L j ∣ L i → j = i
  refine ⟨D, filter_subset _ _, ?_, ?_⟩
  · exact fun i hi j hj => (mem_filter.mp hj).2 i (mem_filter.mp hi).1
  · simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i hi
    let E := S.filter fun j => L j ∣ L i
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image E L
      ⟨i, mem_filter.mpr ⟨hi, dvd_refl _⟩⟩
    obtain ⟨hjs,hji⟩ := mem_filter.mp hj
    have hjd : j ∈ D := by
      refine mem_filter.mpr ⟨hjs, ?_⟩
      intro k hk hkj
      have hle := hmin k (mem_filter.mpr ⟨hk, hkj.trans hji⟩)
      apply hinj k hk j hjs
      exact le_antisymm (Nat.le_of_dvd (hpos j hjs) hkj) hle
    calc
      weight i = (if L j ∣ L i then weight i else 0) := by simp [hji]
      _ ≤ ∑ k ∈ D, if L k ∣ L i then weight i else 0 := by
        apply Finset.single_le_sum (f := fun k => if L k ∣ L i then weight i else 0) _ hjd
        intro k _
        split
        · exact wt_nonneg _
        · exact le_rfl

lemma fiber (H : Valid T) {L : ℕ → ℕ} (hL : ∀ i ∈ T, Label T i (L i))
    {S : Finset ℕ} (hS : S ⊆ T) (p : ℕ) (hp : p.Prime)
    (hc : ∀ i ∈ S, (L i).maxPrimeFac = p) :
    (∑ i ∈ S, weight i) ≤ weight p ∧
    ((∑ i ∈ S, weight i) = weight p → ∀ i ∈ S, i = p) := by
  classical
  have hl : ∀ i ∈ S, 1 < L i := fun i hi =>
    (label_info H (hS hi) (hL i (hS hi))).1
  have hd : ∀ i ∈ S, p ∣ L i := fun i hi => (hc i hi) ▸ Nat.maxPrimeFac_dvd
  by_cases hx : ∃ i ∈ S, L i = p
  · obtain ⟨i,hi,he⟩ := hx
    have hb := (block_bound H hL (hS hi) hS (by rw [he]; exact hd)
      (fun j hj => (hc j hj).trans (hc i hi).symm)).2 (he.symm ▸ hp)
    rw [he] at hb
    exact hb
  have hinj : ∀ i ∈ S, ∀ j ∈ S, L i = L j → i = j :=
    fun i hi j hj => labels_inj H (hS hi) (hS hj) (hL i (hS hi)) (hL j (hS hj))
  obtain ⟨D,hD,hanti,hle⟩ := cover (L := L) (S := S)
    (fun i hi => by have := hl i hi; omega) hinj
  let e := fun i => L i / p
  let B := fun j => ∑ i ∈ S with L j ∣ L i, weight i
  have hem : ∀ i ∈ D, p * e i = L i := fun i hi => Nat.mul_div_cancel' (hd i (hD hi))
  have hbig : ∀ i ∈ D, 1 < e i := by
    intro i hi
    have h1 := hl i (hD hi)
    have h2 := hem i hi
    have h3 : L i ≠ p := fun h => hx ⟨i,hD hi,h⟩
    by_contra! h
    rcases (show e i = 0 ∨ e i = 1 by omega) with h0 | h0
    · rw [h0, mul_zero] at h2; omega
    · rw [h0, mul_one] at h2; omega
  have hf : ∀ i ∈ D, e i ∣ L i :=
    fun i hi => Nat.div_dvd_of_dvd (hd i (hD hi))
  have hsm : ∀ i ∈ D, ∀ q : ℕ, q.Prime → q ∣ e i → q ≤ p := by
    intro i hi q hq hqd
    have := hl i (hD hi)
    exact (Nat.le_maxPrimeFac (by omega : L i ≠ 0) hq (hqd.trans (hf i hi))).trans_eq
      (hc i (hD hi))
  have hanti' : ∀ i ∈ D, ∀ j ∈ D, e i ∣ e j → i = j := by
    intro i hi j hj h
    apply hanti i hi j hj
    rw [← hem i hi, ← hem j hj]
    exact mul_dvd_mul (dvd_refl p) h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hb : ∀ i ∈ D, ∀ q : ℕ, 1 < q → q ∣ e i → (p : ℝ) * B i ≤ cap q / e i := by
    intro i hi q hq hqd
    let K := S.filter fun j => L i ∣ L j
    have hk : K ⊆ S := filter_subset _ _
    have hb0 : B i ≤ cap q / L i :=
      (block_bound H hL (hS (hD hi)) (hk.trans hS)
        (fun j hj => (mem_filter.mp hj).2)
        (fun j hj => (hc j (hk hj)).trans (hc i (hD hi)).symm)).1 q hq (hqd.trans (hf i hi))
    have hi' : (0 : ℝ) < e i := by exact_mod_cast (show 0 < e i by have := hbig i hi; omega)
    rw [← hem i hi, Nat.cast_mul, le_div_iff₀ (by positivity)] at hb0
    rw [le_div_iff₀ hi', mul_comm (p : ℝ), mul_assoc]
    exact hb0
  have ha := (anti (p+D.sup e) p (D.sup e) D e (fun i => (p : ℝ) * B i) le_rfl hp.one_lt
    (fun i hi => ⟨hbig i hi, Finset.le_sup (f := e) hi⟩) hsm hanti' hb).1
  rw [← Finset.mul_sum, mul_comm, ← lt_div_iff₀ hp', sqrt_div_self p hp.one_lt] at ha
  have hlt := hle.trans_lt ha
  exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩


theorem endpoint (H : Valid T) :
    (∑ i ∈ T, weight i) ≤ ∑ p ∈ T.biUnion Nat.primeFactors, weight p ∧
    ((∑ i ∈ T, weight i) = ∑ p ∈ T.biUnion Nat.primeFactors, weight p ↔
      ∀ i ∈ T, i.Prime) := by
  classical
  let L := fun i => if h : i ∈ T then Classical.choose (labels_exist H i h) else 0
  have hL : ∀ i ∈ T, Label T i (L i) := by
    intro i hi
    simpa [L, hi] using Classical.choose_spec (labels_exist H i hi)
  let P := T.biUnion Nat.primeFactors
  let f := fun i => (L i).maxPrimeFac
  have hmap : ∀ i ∈ T, f i ∈ P := by
    intro i hi
    have hl := label_info H hi (hL i hi)
    exact mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨Nat.prime_maxPrimeFac_of_one_lt hl.1, Nat.maxPrimeFac_dvd.trans hl.2,
        by have := H.large i hi; omega⟩⟩
  have hpr : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp hi).1
  let F := fun p => T.filter fun i => f i = p
  have hlocal : ∀ p ∈ P, (∑ i ∈ F p, weight i) ≤ weight p ∧
      ((∑ i ∈ F p, weight i) = weight p → ∀ i ∈ F p, i = p) :=
    fun p hp => fiber H hL (filter_subset _ _) p (hpr p hp) (fun _ hi => (mem_filter.mp hi).2)
  have hsum : (∑ p ∈ P, ∑ i ∈ F p, weight i) = ∑ i ∈ T, weight i :=
    sum_fiberwise_of_maps_to hmap weight
  constructor
  · rw [← hsum]
    exact sum_le_sum fun p hp => (hlocal p hp).1
  constructor
  · intro heq i hi
    have hfi := hmap i hi
    have he : (∑ j ∈ F (f i), weight j) = weight (f i) := by
      by_contra hn
      have hlt : (∑ p ∈ P, ∑ j ∈ F p, weight j) < ∑ p ∈ P, weight p :=
        sum_lt_sum (fun p hp => (hlocal p hp).1)
          ⟨f i,hfi,lt_of_le_of_ne (hlocal (f i) hfi).1 hn⟩
      exact hlt.ne (hsum.trans heq)
    exact ((hlocal (f i) hfi).2 he i (mem_filter.mpr ⟨hi,rfl⟩)).symm ▸ hpr (f i) hfi
  · intro ht
    have hPT : T.biUnion Nat.primeFactors = T := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
        have h := Nat.mem_primeFactors.mp hpi
        have he : p = i := (Nat.prime_dvd_prime_iff_eq h.1 (ht i hi)).mp h.2.1
        exact he.symm ▸ hi
      · intro hp
        exact mem_biUnion.mpr ⟨p,hp,Nat.mem_primeFactors.mpr
          ⟨ht p hp,dvd_refl _,(ht p hp).ne_zero⟩⟩
    rw [hPT]

/-- The complete statement, with no auxiliary definitions in its type. -/
theorem two_primitive_inverse_sqrt (A : Finset ℕ)
    (h₁ : ∀ a ∈ A, 1 < a)
    (h₂ : ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b)
    (h₃ : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → ¬ a ∣ b * c) :
    (∑ a ∈ A, 1 / Real.sqrt (a : ℝ)) ≤ ∑ p ∈ A.biUnion Nat.primeFactors, 1 / Real.sqrt (p : ℝ) ∧
    ((∑ a ∈ A, 1 / Real.sqrt (a : ℝ)) = ∑ p ∈ A.biUnion Nat.primeFactors, 1 / Real.sqrt (p : ℝ) ↔
      ∀ a ∈ A, Nat.Prime a) :=
  endpoint ⟨h₁,h₂,h₃⟩

end TwoPrimitive
end
