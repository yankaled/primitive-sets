import RangeBase
import BandCore

/-! At a change of prime within the permitted range, both slice comparisons
use layers wholly inside the mask. Consequently the same strict inequalities
apply even at exponent one and at either end of the band. -/
open Set
namespace Whole.RangeOpt
open Last

variable {I : Set ℕ} {p r m d a N ℓ k j : ℕ} {s h : ℝ}

lemma flat_class (hp : p.Prime) (hi : IdealOK I) (hb : Band I a N)
    (fl : Flat I r) (hrp : r < p) :
    ∃ j, a ≤ j ∧ j ≤ N ∧ boundary I ∩ allowed p a N = rough p j := by
  obtain ⟨i,hai,hiN,he⟩ := projection_flat hp hi hb fl hrp
  refine ⟨i,hai,hiN,?_⟩
  ext n
  constructor
  · rintro ⟨hn,h0,_,_,hc⟩
    exact ⟨⟨h0,(he n h0 hc).mp hn⟩,hc⟩
  rintro ⟨⟨h0,hr⟩,hc⟩
  exact ⟨(he n h0 hc).mpr hr,h0,hr.symm ▸ hai,hr.symm ▸ hiN,hc⟩

lemma masked_coeff (hd : d ≠ 0) (hc : ∀ q : ℕ, q.Prime → q ∣ d → p ≤ q)
    (hm : p ≤ m) (hl : a ≤ rank d + j) (hu : rank d + j ≤ N) :
    mass (masked p a N s h) ((fun x => d*x) '' rough m j) =
      (d : ℝ)^(-s) * U m j s (h+Real.log d) := by
  rw [← rough_coeff hd]
  unfold mass
  apply tsum_congr
  intro n
  by_cases he : n ∈ (fun x => d*x) '' rough m j
  · rw [indicator_of_mem he, indicator_of_mem he, masked]
    apply indicator_of_mem
    obtain ⟨x,hx,rfl⟩ := he
    refine ⟨mul_ne_zero hd hx.1.1,?_,?_,?_⟩
    · rwa [rank_mul hd hx.1.1,hx.1.2]
    · rwa [rank_mul hd hx.1.1,hx.1.2]
    intro q hq hqdx
    exact (hq.dvd_mul.mp hqdx).elim (hc q hq) (fun hq' => hm.trans (hx.2 _ hq hq'))
  simp only [indicator_of_notMem he]

lemma inside_gap (hb : Band I a N) (hc : Clean p a I) (g : Gap I r m d ℓ k) :
    a ≤ rank d + 1 + ℓ ∧ rank d + k ≤ N ∧ ∀ q : ℕ, q.Prime → q ∣ d → p ≤ q := by
  have low : a ≤ rank d + 1 + ℓ := by
    by_contra! e
    have hx := rough_pow g.hm ℓ
    have hd := mul_ne_zero g.hr.ne_zero g.hd
    have hm := hb.1 _ (mul_ne_zero hd hx.1.1) (by
      rw [rank_mul hd hx.1.1, rank_prime g.hr g.hd, hx.1.2]
      exact e)
    exact lt_irrefl ℓ ((g.upper hx).mp hm)
  have gap := g.gap
  have hx := rough_pow g.hm (k - 1)
  have hin := (g.lower hx).mpr (by omega)
  have high := hb.2 _ hin
  rw [rank_mul g.hd hx.1.1,hx.1.2] at high
  refine ⟨low,by omega,?_⟩
  intro q hq hqd
  exact hc _ hin (by rw [rank_mul g.hd hx.1.1,hx.1.2]; omega)
    q hq (dvd_trans hqd (Nat.dvd_mul_right ..))

lemma impossible_gap (hpr : p ≤ r) (hh : 0 ≤ h) (hi : IdealOK I) (hb : Band I a N)
    (hc : Clean p a I) (hw : Summable (masked p a N s h)) (ho : Optimal (masked p a N s h) I)
    (sh : Shift I) (comp : Comparison s) (g : Gap I r m d ℓ k) : False := by
  have nn : ∀ n, 0 ≤ masked p a N s h n := Set.indicator_nonneg (fun n _ => wt_nonneg s hh n)
  have gap := g.gap
  obtain ⟨lo,up,cd⟩ := inside_gap hb hc g
  have hm := hpr.trans g.lt.le
  have hdel := deletion (t := ℓ+1) hw nn hi ho sh g (by omega) gap
  rw [masked_coeff (j := ℓ+1) g.hd cd hm (by omega) (by omega),
      masked_coeff (j := k) g.hd cd hm (by omega) (by omega)] at hdel
  have hy : 0 ≤ h + Real.log d :=
    add_nonneg hh (Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr g.hd)))
  have first := le_of_mul_le_mul_left hdel
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero g.hd)) _)
  have strict := comp r m ℓ k _ g.hr g.hm g.lt g.next gap hy first
  have hd := mul_ne_zero g.hr.ne_zero g.hd
  have hrd := rank_prime g.hr g.hd
  have crd : ∀ q : ℕ, q.Prime → q ∣ r*d → p ≤ q := by
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with e|e
    · exact (Nat.prime_dvd_prime_iff_eq hq g.hr).mp e ▸ hpr
    exact cd q hq e
  have hadd := addition (t := k-1) hw nn hi ho g (by omega) (by omega)
  rw [masked_coeff (j := k-1) hd crd hm (by omega) (by omega),
      masked_coeff (j := ℓ) hd crd hm (by omega) (by omega)] at hadd
  have he : h + Real.log (↑(r*d) : ℝ) = h + Real.log d + Real.log r := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr g.hr.ne_zero)
      (Nat.cast_ne_zero.mpr g.hd)]
    ac_rfl
  rw [he] at hadd
  exact strict.not_ge (le_of_mul_le_mul_left hadd
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) _))

theorem band_class (hp : p.Prime) (_ha : 1 ≤ a) (_han : a ≤ N) (_hs : 1 ≤ s) (hh : 0 ≤ h)
    (hi : IdealOK I) (hb : Last.Band I a N) (hc : Clean p a I)
    (hw : Summable (masked p a N s h)) (ho : Optimal (masked p a N s h) I)
    (sh : Shift I) (comp : Comparison s) :
    ∃ j, a ≤ j ∧ j ≤ N ∧ boundary I ∩ allowed p a N = rough p j := by
  have bound : ∃ N, ∀ n ∈ I, rank n < N := ⟨N,hb.2⟩
  rcases last_prime sh hi.1 bound with fl|⟨r,m,hr,hm,hrm,nxt,fl,bad⟩
  · exact flat_class hp hi hb fl hp.pos
  rcases lt_or_ge r p with hlt|hle
  · exact flat_class hp hi hb fl hlt
  obtain ⟨d,ℓ,k,g⟩ := gap_exists sh hi bound hr hm hrm nxt fl bad
  exact (impossible_gap hle hh hi hb hc hw ho sh comp g).elim

end Whole.RangeOpt
