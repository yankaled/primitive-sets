import KBlockProof
noncomputable section
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000
namespace Whole.Grid.K

variable {p : PP} {a b c k j : ℕ} {u : List ℕ} {us vs : Tables}

def Enclosed (p : PP) (k j a b : ℕ) (vs : Tables) : Prop :=
    |(S:ℝ)*(acc p k j b - acc p k j a) - (ticks:ℝ)*cells vs k j| ≤
      ((b:ℝ) - a) * rad

lemma cells_cons : cells (u::vs) k j = cent u k j + cells vs k j := by rfl

lemma cells_append : cells (us++vs) k j = cells us k j + cells vs k j := by
  induction us with
  | nil => exact (zero_add _).symm
  | cons u rest ih => rw [List.cons_append,cells_cons,ih,cells_cons,add_assoc]

lemma Enclosed.join (h : Enclosed p k j a b us) (g : Enclosed p k j b c vs) :
    Enclosed p k j a c (us++vs) := by
  unfold Enclosed at *
  rw [cells_append,Nat.cast_add]
  rw [abs_le] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

lemma Covers.order (hc : Covers a b vs) : a ≤ b := by
  induction hc with
  | empty => exact le_rfl
  | push _ _ _ _ ih => omega
  | join _ _ ih jh => exact ih.trans jh
  | reduce _ _ ih => exact ih

lemma target_error {x : ℝ} (h : (target u k j).Ok x) :
    |(S:ℝ)*x - (ticks:ℝ)*cent u k j| ≤ rad := by
  let v := ticks * cent u k j
  have hl : (↑(v-rad):ℝ) ≤ (S:ℝ)*x := h.1
  have hu : (S:ℝ)*x ≤ (↑(v+rad):ℝ) := h.2
  have hv : (v:ℝ) ≤ (↑(v-rad):ℝ) + rad := by
    exact_mod_cast (show v ≤ v-rad+rad by omega)
  rw [Nat.cast_add] at hu
  rw [← Nat.cast_mul]
  change |(S:ℝ)*x - (v:ℝ)| ≤ rad
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hv]

lemma initial_enclosure {ws : List ℕ} (hp : Side p)
    (hr : LogRows a ws) (he : block a ws u = true) (hs : 0 < ws.length)
    (hn : a+ws.length ≤ 5965) (hk : k < 22) (hj : j ≤ 128) :
    Enclosed p k j a (a+ws.length) [u] := by
  have hh : inside (target u k j) (subTotal a ws k j) = true :=
    tab_ok (f:=fun i r => inside (target u i r) (subTotal a ws i r)) he hk hj
  have ht := target_error (inside_ok hh (subTotal_ok hp hr hn hk hj))
  have hrad : (0:ℝ) ≤ rad := Nat.cast_nonneg _
  have hL : (1:ℝ) ≤ ws.length := by exact_mod_cast hs
  unfold Enclosed
  rw [show cells [u] k j = cent u k j by rw [cells_cons]; exact Nat.add_zero _, Nat.cast_add]
  exact ht.trans ((show (rad:ℝ) = 1 * (rad:ℝ) by ring).trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [hL]) hrad))

theorem Covers.sound (hp : Side p) (cov : Covers a b vs) (hb : b ≤ 5965)
    (hk : k < 22) (hj : j ≤ 128) : Enclosed p k j a b vs := by
  induction cov with
  | empty =>
    unfold Enclosed
    simp only [show cells [] k j = 0 from rfl,Nat.cast_zero,sub_self,mul_zero,
      zero_mul,abs_zero,le_refl]
  | push logs cert pos rest ih =>
    exact (initial_enclosure hp logs cert pos (rest.order.trans hb) hk hj).join (ih hb)
  | join _ right ih jh => exact (ih (right.order.trans hb)).join (jh hb)
  | @reduce a b vs v _ h ih =>
    have h1 : Nat.beq (cells vs k j) (cent v k j) = true := tab_ok (f := fun a b => Nat.beq (cells vs a b) (cent v a b)) h hk hj
    have he : cells [v] k j = cells vs k j := by
      rw [cells_cons, Nat.beq_eq.mp h1]
      exact Nat.add_zero _
    unfold Enclosed
    rw [he]
    exact ih hb
end Whole.Grid.K
