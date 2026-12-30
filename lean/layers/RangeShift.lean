import RangeBase

/-! The exchange of two prime factors preserves the rank window.
If a prime slice violates the shift condition, both primes are above
the cutoff. The weight ratio therefore still transports the two exchanges
after the weight is set to zero outside the window. -/

open Set
namespace Whole.RangeOpt

private theorem replace_prime {z a N p q i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (zq : z ≤ q) (hi : i ≠ 0)
    (h : p*i ∈ allowed z a N) : q*i ∈ allowed z a N := by
  have e : rank (q*i) = rank (p*i) := by rw [Last.rank_prime hq hi, Last.rank_prime hp hi]
  refine ⟨mul_ne_zero hq.ne_zero hi, e.symm ▸ h.2.1, e.symm ▸ h.2.2.1, ?_⟩
  intro t ht hd
  rcases ht.dvd_mul.mp hd with hd|hd
  · rwa [(Nat.prime_dvd_prime_iff_eq ht hq).mp hd]
  exact h.2.2.2 t ht (dvd_mul_of_dvd_right hd _)

private theorem masked_ratio {z a N p q : ℕ} {h : ℝ}
    (hh : 0 ≤ h) (hp : p.Prime) (hq : q.Prime) (zp : z ≤ p) (zq : z ≤ q)
    (s : ℝ) (S : Set ℕ) (hz : 0 ∉ S) :
    (fun i => ratio s h p q i * S.indicator (masked z a N s h ∘ (p * ·)) i) =
      S.indicator (masked z a N s h ∘ (q * ·)) := by
  ext i
  by_cases he : i ∈ S
  · have hi : i ≠ 0 := fun e => hz (e ▸ he)
    rw [indicator_of_mem he,indicator_of_mem he, Function.comp_apply, Function.comp_apply]
    unfold masked
    by_cases hpi : p*i ∈ allowed z a N
    · rw [indicator_of_mem hpi, indicator_of_mem (replace_prime hp hq zq hi hpi)]
      exact ratio_eq s hh hp hq hi
    have hqi : q*i ∉ allowed z a N := fun h => hpi (replace_prime hq hp zp hi h)
    rw [indicator_of_notMem hpi, indicator_of_notMem hqi, mul_zero]
  simp [he]

theorem shift {z a N : ℕ} {s h : ℝ} {I : Set ℕ} (hh : 0 ≤ h) (hi : IdealOK I)
    (hb : Last.Band I a N) (hc : Clean z a I) (hw : Summable (masked z a N s h))
    (ho : Optimal (masked z a N s h) I) : Shift I := by
  intro p q u hp hq pq pu
  by_contra qu
  have hn : ∀ n, 0 ≤ masked z a N s h n := Set.indicator_nonneg (fun _ _ => wt_nonneg s hh _)
  let T := alt I p q
  let C := lost I p q
  have tu : u ∈ T := ⟨pu,qu⟩
  have tz : 0 ∉ T := fun a => hi.1 (by simpa using a.1)
  have cz : 0 ∉ C := fun a => a.1.1 (mul_zero _)
  have uz : 0 < u := Nat.pos_of_ne_zero (fun z => tz (z ▸ tu))
  have low : a ≤ rank (p*u) := by
    by_contra! hlt
    apply qu
    apply hb.1 _ (mul_ne_zero hq.ne_zero uz.ne')
    rwa [Last.rank_prime hq uz.ne', ← Last.rank_prime hp uz.ne']
  have clean := hc _ pu low
  have zp := clean p hp (dvd_mul_right p u)
  have zq := zp.trans pq.le
  have inc : p*u ∈ allowed z a N :=
    ⟨mul_ne_zero hp.ne_zero uz.ne', low, (hb.2 _ pu).le, clean⟩
  let R := ratio s h p q
  let f := T.indicator (masked z a N s h ∘ (p * ·))
  let g := C.indicator (masked z a N s h ∘ (p * ·))
  have sf : Summable f := (hw.comp_injective (mul_inj hp.pos)).indicator _
  have sg : Summable g := (hw.comp_injective (mul_inj hp.pos)).indicator _
  have fnn : ∀ i, 0 ≤ f i := Set.indicator_nonneg (fun _ _ => hn _)
  have gnn : ∀ i, 0 ≤ g i := Set.indicator_nonneg (fun _ _ => hn _)
  have sn : Summable (fun i => R (2*i) * f i) :=
    (sf.mul_left ((q:ℝ)^(-s) / (p:ℝ)^(-s))).of_nonneg_of_le
      (fun i => mul_nonneg (ratio_nonneg s hh p q _) (fnn i))
      (fun i => mul_le_mul_of_nonneg_right (ratio_bound s hh hp pq _) (fnn i))
  have sc : Summable (fun i => R i * g i) := by
    unfold R g
    rw [masked_ratio hh hp hq zp zq s C cz]
    exact (hw.comp_injective (mul_inj hq.pos)).indicator _
  have tr := transport_tails (u := (2 * ·)) (v := id) sf sg fnn gnn (ratio_nonneg s hh p q)
    (ratio_mono s hh hp pq) (exchange_tail hw hn hi ho hp q) sn sc
  have su : Summable (fun i => R i * f i) := by
    unfold R f
    rw [masked_ratio hh hp hq zp zq s T tz]
    exact (hw.comp_injective (mul_inj hq.pos)).indicator _
  have lt : (∑' i, R i * f i) < ∑' i, R (2*i) * f i := by
    apply su.tsum_lt_tsum (i := u) _ _ sn
    · exact fun i => mul_le_mul_of_nonneg_right (ratio_mono s hh hp pq (by omega)) (fnn i)
    · have lp : Real.log u < Real.log ((2*u : ℕ) : ℝ) :=
        Real.log_lt_log (by exact_mod_cast uz) (by exact_mod_cast (show u < 2*u by omega))
      apply mul_lt_mul_of_pos_right (ratio_step s hh hp pq lp)
      unfold f
      rw [indicator_of_mem tu, Function.comp_apply, masked, indicator_of_mem inc]
      exact wt_pos s hh (hp.two_le.trans (Nat.le_mul_of_pos_right p uz))
  have contra : (∑' i, R i * f i) < ∑' i, R i * g i := lt.trans_le tr
  unfold R f g at contra
  rw [masked_ratio hh hp hq zp zq s T tz, masked_ratio hh hp hq zp zq s C cz] at contra
  exact (not_lt_of_ge (exchange_gain hw hn hi ho hp hq)) contra

end Whole.RangeOpt
