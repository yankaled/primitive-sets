import KExp

/-! Natural-number evaluation of Euler's finite zeta transform. The two
parities are summed separately. Every final logarithm includes a shift
of one to retain the negative endpoint allowed by the transform. -/
namespace Whole.Grid.K
namespace Z

def choose (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun r a => Nat.div (Nat.mul a (Nat.sub 400 r)) (Nat.add r 1)) n

def tail (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.pow 2 400)
    (fun r a => Nat.sub a (choose r)) n

def stop (k : Nat) : Nat :=
  let m := Nat.pow 2 (Nat.div 239 k)
  bif Nat.ble m 200 then m else 200

def gap (a b : I) : I := ⟨Nat.sub a.lo b.hi, Nat.sub a.hi b.lo⟩
def idx (r b : Nat) := Nat.add (Nat.mul 2 r) b
def factor (r : Nat) : I := gap (logOne (unit.smul (Nat.add r 1))) unit
def root (v : I) (r : Nat) : I := negExp ((factor r).mul v)

def partialRow (v : I) (k b m : Nat) : I :=
  Nat.rec (motive := fun _ => I) ⟨0,0⟩ (fun r a =>
    let n := idx r b
    a.add (((root v n).pow k).smul (tail (Nat.add n 1)))) m

def row (v : I) (k b : Nat) : I :=
  ((partialRow v k b (stop k)).div (Nat.pow 2 400)).add ⟨0,Nat.mul 400 (Nat.pow 2 656)⟩

def numerator (v : I) (k : Nat) : I :=
  (gap (row v k 0) (row v k 1)).add ⟨0,Nat.pow 2 496⟩

def denominator (v : I) (k : Nat) : I :=
  gap unit (((root v 1).pow k).smul 2)

def quotient (a b : I) : I :=
  ⟨Nat.div (Nat.mul a.lo S) b.hi, up (Nat.mul a.hi S) b.lo⟩

def ratio (v : I) (k : Nat) : I := quotient (numerator v k) (denominator v k)
def extra (k : Nat) : Nat := Nat.mul (Nat.mul 3 k) (negExp (unit.smul 120)).hi
def pad (z : I) (e : Nat) : Nat := Nat.add (Nat.sub z.hi z.lo) e
def widen (z : I) (e : Nat) : I := ⟨Nat.sub z.lo e, Nat.add z.hi e⟩
def value (v : I) (k e : Nat) : I :=
  let z := logOne (ratio v k)
  widen z (pad z e)

def valid (v : I) (k e : Nat) : Bool :=
  let a := ratio v k
  let z := logOne a
  Nat.ble 1 (denominator v k).lo && Nat.ble S (Nat.mul 2 a.lo) &&
    Nat.ble (pad z e) z.lo

def all (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k b => b && f k) n

def pole (k : Nat) : I := value unit k (extra k)
def poleValid : Bool := all (fun j => valid unit (Nat.add j 2) (extra (Nat.add j 2))) 223
def first (n : Nat) (t : I) : I :=
  widen (unit.add ((unit.smul (Nat.sub 5880 n)).div 14)) t.hi

end Z

def logs (n : Nat) (t : I) (k : Nat) : I :=
  bif Nat.ble n 4200 then
    bif Nat.ble k 1 then Z.first n t else Z.pole k
  else Z.value (unit.add t) k 0

def logValid (n : Nat) (t : I) : Bool :=
  bif Nat.ble n 4200 then Z.poleValid
  else Z.all (fun j => Z.valid (unit.add t) (Nat.add j 1) 0) 224

end Whole.Grid.K
