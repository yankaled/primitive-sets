import KNodeProof
import KZetaProof
import KRankProof
noncomputable section
open Finset
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

namespace Whole.Grid.K
variable {n w k j : ℕ} {ws : List ℕ}

lemma proxy_ok (hn : n < 5965) (hc : logCheck n w = true)
    (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 224) :
    (proxy w d).LogOK (base ((n:ℤ)-5880) d - spread ((n:ℤ)-5880) d) ∧
    (proxy w d).LogOK (base ((n:ℤ)-5880) d + spread ((n:ℤ)-5880) d) := by
  simp only [logCheck,Bool.and_eq_true] at hc
  obtain ⟨lo,hi⟩ := logs_ok (node_ok hn) hc.1 d hl hu
  have h := Z.all_true hc.2 (d-1) (by omega)
  rw [show Nat.add (d-1) 1 = d by change d-1+1=d; omega] at h
  exact ⟨inside_ok h lo,inside_ok h hi⟩

lemma seq_eq (n w k j : ℕ) : seq n w k j = rank (cm k) (proxy w) (prime (node n)) j := by
  unfold seq cm
  cases Nat.ble k 17 <;> cases Nat.ble k 19 <;> rfl

abbrev PP := ℕ → ℤ → ℕ → ℝ
def Side (p : PP) := p = lowerPower ∨ p = upperPower

variable {p : PP}

def acc (p : PP) (k j n : ℕ) := ∑ a ∈ range n, Fixed.point p k j ((a:ℤ)-5880)

lemma contrib_ok (hp : Side p) (hn : n < 5965) (hc : logCheck n w = true)
    (hk : k < 22) (hj : j ≤ 128) :
    (contrib n w k j).Ok (Fixed.point p k j ((n:ℤ)-5880)) := by
  have h0 := node_ok hn
  obtain ⟨h1,h2,_⟩ := lookup hk
  have hr (a : ℕ) (ha : a.Prime) (_ : a < 7) := prime_ok h0 a ha
  have h := rank_ok (Fixed.cutoff_ok k) (proxy_ok hn hc) hr j hj
  rw [contrib,seq_eq,h1,Fixed.point,←h2]
  apply (weight_ok h0 k).mul
  rcases hp with rfl|rfl
  · exact h.1
  · exact h.2

lemma subTotal_ok (hp : Side p) (hs : LogRows n ws) (hn : n+ws.length ≤ 5965)
    (hk : k < 22) (hj : j ≤ 128) :
    (subTotal n ws k j).Ok (acc p k j (n+ws.length) - acc p k j n) := by
  induction hs with
  | nil =>
    rw [List.length_nil,Nat.add_zero,sub_self]
    change (I.mk 0 0).Ok 0
    simp only [I.Ok,Nat.cast_zero,mul_zero,le_refl,and_self]
  | @cons n w ws head _ ih =>
    rw [List.length_cons] at hn ⊢
    have e := ih (by omega)
    have h := (contrib_ok hp (by omega) head hk hj).add e
    rw [subTotal]
    refine (show Fixed.point p k j ((n:ℤ)-5880) + (acc p k j (n.succ+ws.length) - acc p k j n.succ) =
      acc p k j (n+(ws.length+1)) - acc p k j n from ?_) ▸ h
    rw [show n.succ + ws.length = n+(ws.length+1) by omega]
    unfold acc
    rw [sum_range_succ (n:=n)]
    ring

lemma tab_ok {f : ℕ → ℕ → Bool} (h : checkTab f = true)
    (hk : k < 22) (hj : j ≤ 128) : f k j = true :=
  Z.all_true (Z.all_true h k hk) j (by omega)

end Whole.Grid.K
