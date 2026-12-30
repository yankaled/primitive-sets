import KZBounds
import KExpProof

/-! Kernel-checked intervals for both endpoints used by the Möbius sums. -/
namespace Whole.Grid.K

theorem logs_ok {n : ℕ} {t : I}
    (ht : t.Ok (time ((n:ℤ)-5880))) (he : logValid n t = true)
    (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 224) :
    (logs n t k).LogOK (base ((n:ℤ)-5880) k - spread ((n:ℤ)-5880) k) ∧
    (logs n t k).LogOK (base ((n:ℤ)-5880) k + spread ((n:ℤ)-5880) k) :=
  Z.logs_aux (fun {_ _} ha => negExp_ok ha) (fun {_ _} ha hp => logOne_ok ha hp)
    ht he k hl hu

end Whole.Grid.K
