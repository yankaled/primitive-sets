import KProof
set_option exponentiation.threshold 5000
set_option maxRecDepth 8000
namespace Whole.Grid.K
lemma S_pos : 0 < S := by change 0 < (2:ℕ)^896; positivity
lemma Spos : 0 < (S:ℝ) := by exact Nat.cast_pos.mpr S_pos

lemma flo (a b : ℕ) : (↑(a/b):ℝ) * b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
lemma cei (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  have h := Nat.mod_add_div (a + (b-1)) b
  have hm := Nat.mod_lt (a + (b-1)) hb
  have hn : a ≤ up a b * b := by
    change a ≤ ((a+(b-1))/b)*b
    rw [Nat.mul_comm]
    omega
  exact_mod_cast hn

variable {x y : ℝ} {a b : I}

lemma unit_ok : unit.Ok 1 := by
  change (S:ℝ) ≤ (S:ℝ)*1 ∧ (S:ℝ)*1 ≤ (S:ℝ)
  rw [mul_one]
  exact ⟨le_rfl,le_rfl⟩

lemma I.Ok.nn (ha : a.Ok x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg a.lo).trans ha.1) Spos

lemma I.Ok.pos (ha : a.Ok x) (hp : 0 < a.lo) : 0 < x :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hp) ha.1) Spos.le

lemma I.Ok.add (ha : a.Ok x) (hb : b.Ok y) : (a.add b).Ok (x+y) := by
  change ((↑(a.lo+b.lo):ℝ) ≤ (S:ℝ)*(x+y) ∧ (S:ℝ)*(x+y) ≤ (↑(a.hi+b.hi):ℝ))
  simp only [Nat.cast_add,mul_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma I.Ok.smul (ha : a.Ok x) (n : ℕ) : (a.smul n).Ok (x*n) := by
  change (↑(a.lo*n):ℝ) ≤ (S:ℝ)*(x*n) ∧ (S:ℝ)*(x*n) ≤ (↑(a.hi*n):ℝ)
  simp only [Nat.cast_mul,←mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right ha.1 (by positivity),mul_le_mul_of_nonneg_right ha.2 (by positivity)⟩

lemma I.Ok.div (ha : a.Ok x) (n : ℕ) (hn : 0 < n) : (a.div n).Ok (x/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [I.Ok,←mul_div_assoc,le_div_iff₀ hn',div_le_iff₀ hn']
  exact ⟨(flo a.lo n).trans ha.1,ha.2.trans (cei a.hi n hn)⟩

lemma I.Ok.mul (ha : a.Ok x) (hb : b.Ok y) : (a.mul b).Ok (x*y) := by
  have hl := flo (a.lo*b.lo) S
  have hu := cei (a.hi*b.hi) S S_pos
  rw [Nat.cast_mul] at hl hu
  have h1 := hl.trans (mul_le_mul ha.1 hb.1 (by positivity) (mul_nonneg Spos.le ha.nn))
  have h2 := (mul_le_mul ha.2 hb.2 (mul_nonneg Spos.le hb.nn) (by positivity)).trans hu
  constructor
  · apply le_of_mul_le_mul_right _ Spos
    exact h1.trans_eq (by ring)
  · apply le_of_mul_le_mul_right _ Spos
    exact (show (S:ℝ)*(x*y)*S = S*x*(S*y) by ring).trans_le h2

lemma I.Ok.pow (ha : a.Ok x) (n : ℕ) : (a.pow n).Ok (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact unit_ok
  | succ n ih => rw [pow_succ]; exact ih.mul ha
end Whole.Grid.K
