import FiveSieve

/-! ## FivePowers -/
section PartFivePowers
/-! Remove higher powers of primes from the sum of Λ(n)/n. -/
noncomputable section
open Real Finset
open scoped ArithmeticFunction
namespace Whole.Five.Powers
open Whole.Large (cum cum_succ)
open Whole.Five.Sieve (pp)

def primes (x : ℕ) := (Icc 1 x).filter Nat.Prime
def geo (p t : ℕ) := ∑ k ∈ Icc 1 t, log p / (p:ℝ)^k
def taken (p x : ℕ) := ∑ k ∈ Icc 1 x with p^k ≤ x, log p / (p:ℝ)^k
def simple (p : ℕ) := if p.Prime then log p / p else 0

theorem exponents (x : ℕ) :
    Dual.D x = ∑ p ∈ primes x, taken p x := by
  have hpow : (∑ d ∈ Icc 1 x with IsPrimePow d, Λ d / d) = Dual.D x := by
    apply sum_filter_of_ne
    intro d _ h
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (fun h₀ => h (by rw [h₀,zero_div]))
  rw [← hpow]
  trans ∑ a ∈ (primes x ×ˢ Icc 1 x) with a.1^a.2 ≤ x,
    log a.1 / (a.1:ℝ)^a.2
  · symm
    apply sum_bij (fun a _ => a.1 ^ a.2)
    · rintro ⟨p,k⟩ h
      simp only [primes,mem_filter,mem_product,mem_Icc] at h
      obtain ⟨⟨⟨_,hp⟩,hk,_⟩,hb⟩ := h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pow_pos hp.pos k,hb⟩,
        (isPrimePow_pow_iff (by omega : k ≠ 0)).mpr hp.isPrimePow⟩
    · rintro ⟨p,k⟩ h ⟨q,l⟩ g he
      simp only [primes,mem_filter,mem_product,mem_Icc] at h g
      obtain ⟨⟨⟨_,hp⟩,hk,_⟩,_⟩ := h
      obtain ⟨⟨⟨_,hq⟩,hl,_⟩,_⟩ := g
      exact Prod.mk.injEq _ _ _ _ |>.mpr (Nat.Prime.pow_inj' hp hq
        (by omega : k ≠ 0) (by omega : l ≠ 0) he)
    · intro d hd
      obtain ⟨hd,⟨p,k,hp,hk,rfl⟩⟩ := mem_filter.mp hd
      have hp' := hp.nat_prime
      have hpx := (mem_Icc.mp hd).2
      have hp1 := (Nat.le_self_pow hk.ne' p).trans hpx
      have hk1 := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp'.two_le k).trans hpx)
      exact ⟨(p,k),mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_le,hp1⟩,hp'⟩,
         mem_Icc.mpr ⟨hk,hk1⟩⟩,hpx⟩,rfl⟩
    · rintro ⟨p,k⟩ h
      simp only [primes,mem_filter,mem_product,mem_Icc] at h
      obtain ⟨⟨⟨_,hp⟩,hk,_⟩,_⟩ := h
      simp only [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow]
  · rw [sum_filter,sum_product]
    simp only [taken,sum_filter]

theorem geo_formula {p : ℕ} (hp : p.Prime) (t : ℕ) :
    geo p t = log p / (p-1) - log p / (((p:ℝ)-1)*p^t) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₁ : (p:ℝ)-1 ≠ 0 := (sub_pos.mpr h).ne'
  have h₂ : (p:ℝ) ≠ 0 := by linarith
  unfold geo
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Icc_succ_top (by omega),ih,pow_succ]
    field_simp
    ring

theorem geo_lb {x p t : ℕ} (hp : p.Prime) (ht : p^t ≤ x) : geo p t ≤ taken p x := by
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    have h := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp.two_le t).trans ht)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂.trans h⟩,(Nat.pow_le_pow_right hp.pos h₂).trans ht⟩
  · intro k _ _
    exact div_nonneg (log_natCast_nonneg _) (by positivity)

theorem taken_le {x p : ℕ} (hp : p.Prime) :
    taken p x ≤ log p / p + pp p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₁ : 0 < (p:ℝ)-1 := sub_pos.mpr h
  have h₂ : 0 < (p:ℝ) := by linarith
  have ht : taken p x ≤ geo p x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity)
  refine ht.trans ?_
  rw [geo_formula hp,pp,if_pos hp]
  refine (sub_le_self _ (div_nonneg (log_natCast_nonneg _) (by positivity))).trans_eq ?_
  field_simp
  ring

theorem taken_ge {x p : ℕ} (hp : p.Prime) (h : p ≤ x) :
    log p / p ≤ taken p x := by
  simpa [geo] using geo_lb (x:=x) (t:=1) hp (by simpa)

theorem cum_eq {x : ℕ} {f : ℕ → ℝ} (hf : ∀ p, ¬p.Prime → f p = 0) :
    cum f (x+1) = ∑ p ∈ primes x, f p := by
  unfold primes
  rw [sum_filter_of_ne (fun p _ h => by_contra fun hn => h (hf p hn))]
  symm
  apply sum_subset
  · intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hp).2)
  · intro p hp hn
    apply hf
    intro h
    exact hn (mem_Icc.mpr ⟨h.one_le,Nat.le_of_lt_succ (mem_range.mp hp)⟩)

theorem upper (x : ℕ) : Dual.D x ≤ cum simple (x+1) + cum pp (x+1) := by
  rw [exponents,cum_eq (f:=simple) (by intro p h; simp [simple,h]),
    cum_eq (f:=pp) (by intro p h; simp [pp,h]),← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := (mem_filter.mp hp).2
  rw [simple,if_pos h]
  exact taken_le h

end Whole.Five.Powers
end
end PartFivePowers

/-! ## FivePowersBounds -/
section PartFivePowersBounds
/-! Lower bound for retained prime powers and an elementary estimate for
the total contribution of all primes above the sieve cutoff. -/
noncomputable section
open Real Finset
namespace Whole.Five.Powers
open Whole.Large (cum cum_succ)
open Whole.Five.Sieve (pp)

def depth (p : ℕ) : ℕ :=
  if p ≤ 2 then 11 else if p ≤ 3 then 9 else if p ≤ 5 then 6 else
  if p ≤ 7 then 5 else if p ≤ 11 then 4 else 3
def credit (p : ℕ) : ℕ :=
  Dual.bot p * (p^(depth p)-p) / ((p-1)*p^(depth p)*p)

theorem depths {p : ℕ} (h : p ∈ primes 19) :
    p ≤ p^(depth p) ∧ p^(depth p) ≤ 20000 := by
  have ht : (List.range 20).all (fun p => decide (p.Prime →
      p ≤ p^(depth p) ∧ p^(depth p) ≤ 20000)) = true := by decide +kernel
  obtain ⟨hp,hp'⟩ := mem_filter.mp h
  have hlt : p < 20 := Nat.lt_succ_of_le (mem_Icc.mp hp).2
  exact (of_decide_eq_true (List.all_eq_true.mp ht p (List.mem_range.mpr hlt))) hp'

theorem credits : 71*scale ≤ 100*∑ p ∈ primes 19, credit p := by decide +kernel

theorem retained {p x : ℕ} (h : p ∈ primes 19) (hx : 20000 ≤ x) :
    (credit p:ℝ) ≤ scale * (taken p x - simple p) := by
  obtain ⟨h₁,h₂⟩ := depths h
  obtain ⟨h₃,hp⟩ := mem_filter.mp h
  have h₄ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp' : 0 < (p:ℝ) := by linarith
  have hp'' : 0 < (p:ℝ)-1 := by linarith
  have hl := (Dual.log_idx hp.pos (by have := (mem_Icc.mp h₃).2; omega)).1
  have hl' := mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr (show (p:ℝ) ≤ (p:ℝ)^depth p by exact_mod_cast h₁))
  have hc : (credit p:ℝ) * (((p:ℝ)-1)*p^(depth p)*p) ≤
      Dual.bot p * ((p:ℝ)^depth p - p) := by
    have hc0 : credit p * ((p-1)*p^(depth p)*p) ≤ Dual.bot p * (p^depth p-p) :=
      Nat.div_mul_le_self _ _
    have hc1 := Nat.cast_le (α:=ℝ) |>.mpr hc0
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.one_le,
        Nat.cast_mul,Nat.cast_sub h₁] at hc1
    push_cast at hc1
    exact hc1
  have hgeo := geo_lb hp (h₂.trans hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub hgeo (le_refl (simple p))) scale_pos.le)
  rw [geo_formula hp,simple,if_pos hp]
  apply le_of_mul_le_mul_right _ (show 0 < ((p:ℝ)-1)*p^(depth p)*p by positivity)
  refine (hc.trans hl').trans_eq ?_
  field_simp
  ring

theorem lower {x : ℕ} (hx : 20000 ≤ x) : cum simple (x+1) + 0.71 ≤ Dual.D x := by
  rw [exponents,cum_eq (f:=simple) (by intro p h; simp [simple,h])]
  have he : 0.71 ≤ ∑ p ∈ primes 19, (taken p x - simple p) := by
    have h := sum_le_sum (s:=primes 19) (fun p hp => retained hp hx)
    rw [← Nat.cast_sum,← Finset.mul_sum] at h
    have ht := Nat.cast_le (α:=ℝ) |>.mpr credits
    rw [Nat.cast_mul,Nat.cast_mul] at ht
    norm_num only [Nat.cast_ofNat] at ht
    apply le_of_mul_le_mul_left _ scale_pos
    linarith only [ht,h]
  have hsub : primes 19 ⊆ primes x := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,hp'⟩
  have hs : (∑ p ∈ primes 19, (taken p x - simple p)) ≤
      ∑ p ∈ primes x, (taken p x - simple p) := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    rw [simple,if_pos hp']
    exact sub_nonneg.mpr (taken_ge hp' (mem_Icc.mp h).2)
  simp only [sum_sub_distrib] at hs he
  linarith only [hs,he]

def G (x : ℝ) := (log x + 2)/x

theorem G_step {x : ℝ} (hx : 2 ≤ x) :
    log x / (x*(x-1)) + G x ≤ G (x-1) := by
  have h : 0 < x := by linarith
  have h' : 0 < x-1 := by linarith
  have ht := log_le_sub_one_of_pos (div_pos h h')
  rw [log_div h.ne' h'.ne'] at ht
  have hc := mul_le_mul_of_nonneg_right ht h'.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h'.ne'] at hc
  have hu := log_le_log h' (show x-1 ≤ x by linarith)
  have ht' : (x-1)*(log x-log (x-1)) ≤ 1 := by linarith only [hc]
  have hh := mul_le_mul_of_nonneg_right (show x ≤ 2*(x-1) by linarith) (sub_nonneg.mpr hu)
  unfold G
  field_simp
  linarith only [ht',hh]

theorem G_sum {x : ℕ} (hx : 20000 ≤ x) :
    cum pp x + G ((x:ℝ)-1) ≤ cum pp 20000 + G (20000-1) := by
  induction x,hx using Nat.le_induction with
  | base => push_cast; exact le_rfl
  | succ x hx ih =>
    rw [cum_succ,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,add_assoc]
    have hx' : 2 ≤ (x:ℝ) := by exact_mod_cast (show 2 ≤ x by omega)
    have hm : pp x ≤ log x / ((x:ℝ)*(x-1)) := by
      unfold pp
      split
      · exact le_rfl
      · exact div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    exact (add_le_add le_rfl ((add_le_add hm le_rfl).trans (G_step hx'))).trans ih

theorem upper_long {x : ℕ} (hx : 20000 ≤ x) :
    Dual.D x ≤ cum simple (x+1) + 757/1000 := by
  have hs := G_sum (x:=x+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hs
  have h₁ : 0 ≤ G (x:ℝ) := div_nonneg (by linarith [log_natCast_nonneg x]) (Nat.cast_nonneg _)
  have h₂ : G (20000-1) ≤ 1/1000 := by
    have h := log_le_log (by norm_num) (show (20000:ℝ)-1 ≤ 20000 by norm_num)
    rw [G,div_le_iff₀ (by norm_num : (0:ℝ) < 20000-1)]
    exact (add_le_add (h.trans Dual.log20k) (le_refl (2:ℝ))).trans (by norm_num)
  have hs' := (le_add_of_nonneg_right h₁).trans (hs.trans (add_le_add Sieve.pp20 h₂))
  exact (upper x).trans (add_le_add le_rfl (hs'.trans (by norm_num)))

end Whole.Five.Powers
end
end PartFivePowersBounds

/-! ## FiveDone -/
section PartFiveDone
/-! Lemma 5 without extra hypotheses. A direct elementary estimate for the
weighted sum over primes replaces the stronger Rosser–Schoenfeld input. -/
noncomputable section
open Real Finset
namespace Whole.Five
open Whole.Large (cum cum_succ delta)
open Powers (simple)

theorem early : 1.3125 ≤ cum simple 11 ∧ cum simple 11 ≤ 1.3128 := by
  have h₂ := Dual.log_code (p:=2) (j:=16384) (by decide) (by decide +kernel)
  have h₃ := Dual.log_code (p:=3) (j:=25968) (by decide) (by decide +kernel)
  have h₅ := Dual.log_code (p:=5) (j:=38042) (by decide) (by decide +kernel)
  have h₇ := Dual.log_code (p:=7) (j:=45995) (by decide) (by decide +kernel)
  have he : Powers.primes 10 = {2,3,5,7} := by decide +kernel
  have ht := Powers.cum_eq (x:=10) (f:=simple) (by intro p h; simp [simple,h])
  rw [he] at ht
  norm_num [Dual.loJ,Dual.hiJ,scale] at h₂ h₃ h₅ h₇
  norm_num [simple] at ht
  rw [if_pos (by decide : Nat.Prime 2),if_pos (by decide : Nat.Prime 3),
    if_pos (by decide : Nat.Prime 5),if_pos (by decide : Nat.Prime 7)] at ht
  constructor <;> linarith only [h₂.1,h₃.1,h₅.1,h₇.1,h₂.2,h₃.2,h₅.2,h₇.2,ht]

theorem simple_split {n : ℕ} (h : 11 ≤ n) :
    cum simple n = cum simple 11 + P n := by
  induction n,h using Nat.le_induction with
  | base =>
    have h : P 11 = 0 := by
      unfold P cum
      apply sum_eq_zero
      intro p hp
      have hn := (mem_range.mp hp).not_ge
      simp [Large.raw,hn]
    rw [h,add_zero]
  | succ n hn ih =>
    have he : simple n = Large.raw 11 n := by simp [simple,Large.raw,hn]
    rw [cum_succ,ih,he,add_assoc]
    exact congrArg (cum simple 11 + ·) (cum_succ _ n).symm

theorem envelope : Envelope := by
  intro p hp hl
  rcases lt_or_ge p 20000 with h|h
  · exact Sieve.below h hp hl
  have h₁ := Powers.upper_long h
  have h₂ := Powers.lower h
  obtain ⟨h₃,h₄⟩ := Dual.D_bounds h
  have h₅ := simple_split (n:=p+1) (by omega)
  have h₆ : P (p+1) = P p + log p / p := by
    rw [P,P,cum_succ,Large.raw,if_pos ⟨hp,by omega⟩]
  have h₇ : log p / p ≤ 0.0005 := (div_le_iff₀
    (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr (Dual.log_big (by exact_mod_cast h)).1
  obtain ⟨h₈,h₉⟩ := early
  constructor
  · linarith only [h₁,h₃,h₅,h₆,h₇,h₉]
  · linarith only [h₂,h₄,h₅,h₈]

theorem lemma5_unconditional {m r : ℕ} (hm : m.Prime) (h : 11 ≤ m)
    (hr : r.Prime) (hrm : r < m) (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    (2*(1+delta m)-1.465)*log m < log r ∧
    ∀ j : ℕ,
      U m (j+1) 1 (1.465 * log m) < U m j 1 (1.465 * log m) ∧
      U m j 1 (2*(1+delta m)*log m) <
        U m (j+1) 1 (2*(1+delta m)*log m) := by
  rw [sub_mul]
  exact ⟨Large.width hm hr (Large.finite_width hm h prev) (predecessor envelope hr hm hrm prev),
    (data envelope hm h).signs⟩

theorem interval {m r : ℕ} (hm : m.Prime) (h : 11 ≤ m)
    (hr : r.Prime) (hrm : r < m) (prev : ∀ p : ℕ, p.Prime → r < p → m ≤ p) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < lo + log r ∧
      ∀ ℓ k : ℕ, ℓ+1 < k →
        U m k 1 lo < U m (ℓ+1) 1 lo ∧ U m ℓ 1 hi < U m (k-1) 1 hi :=
  envelope_interval envelope hm h hr hrm prev

theorem brackets_of_small (expansion : Small.TailExpansion) (small : Small.FiniteSigns) :
    Brackets := by
  intro r m ℓ hr hm hrm prev
  by_cases h : 11 ≤ m
  · obtain ⟨L,H,hl,hg,hw,hk⟩ := interval hm h hr hrm prev
    exact ⟨L,H,hl,hg,hw,hk ℓ⟩
  exact Small.interval expansion small hr hm hrm prev (by omega) ℓ

theorem main_of_small (expansion : Small.TailExpansion) (small : Small.FiniteSigns)
    {s h : ℝ} (hs : 1 < s) (hh : 0 ≤ h) : Main s h hs :=
  main_of_comparison hs hh (comparison_of_brackets hs.le (brackets_of_small expansion small))

end Whole.Five
end
end PartFiveDone
