import KDefs

/-! Directed scalar approximants at scale 2^896. Perform each Horner
step, squaring or odd power update once, then allow for all roundoff. -/
namespace Whole.Grid.K

def eStep (u k f : Nat) := Nat.sub S (Nat.div (Nat.mul u f) (Nat.mul S k))
def eHorner (u n : Nat) := Nat.rec (motive := fun _ => Nat) S
  (fun i f => eStep u (Nat.sub 55 i) f) n
def eSquare (a n : Nat) := Nat.rec (motive := fun _ => Nat) a
  (fun _ f => Nat.div (Nat.mul f f) S) n
def eError := Nat.mul 6 (Nat.pow 2 28)
def negExp (a : I) : I :=
  bif Nat.ble (Nat.mul 896 S) a.lo then ⟨0,1⟩ else
    let u := Nat.div a.lo (Nat.pow 2 28)
    let f := eSquare (eHorner u 55) 28
    ⟨Nat.sub (Nat.sub f eError) (Nat.sub a.hi a.lo),Nat.add f eError⟩

def lSeries (v n : Nat) : Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat)
  (fun _ _ => 0) (fun _ rec k p =>
    bif Nat.ble p (Nat.pow 2 384) then 0 else
      Nat.add (Nat.div (Nat.mul 2 p) (Nat.add (Nat.mul 2 k) 1))
        (rec (Nat.add k 1) (Nat.div (Nat.mul p v) S))) n

def lUnit (p : Nat) : Nat :=
  let z := Nat.div (Nat.mul S (Nat.sub p S)) (Nat.add p S)
  lSeries (Nat.div (Nat.mul z z) S) 256 0 z

def lTwo := lUnit (Nat.mul 2 S)
def lError := Nat.pow 2 396

def logOne (a : I) : I :=
  bif Nat.ble S a.lo then
    let k := Nat.log2 (Nat.div a.lo S)
    let b := Nat.add (Nat.add S (Nat.mul k lTwo)) (lUnit (Nat.div a.lo (Nat.pow 2 k)))
    let e := Nat.add (Nat.mul (Nat.add k 1) lError) 1
    ⟨b, Nat.add (Nat.add b e) (up (Nat.mul S (Nat.sub a.hi a.lo)) a.lo)⟩
  else ⟨Nat.sub (Nat.mul 2 S) (up (Nat.mul S S) a.lo),a.hi⟩

end Whole.Grid.K
