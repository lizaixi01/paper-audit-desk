import Mathlib
import Audit.A1703

set_option autoImplicit false

namespace Sub.S1703h1

def counterG : Fin 7 → Fin 7 → Bool :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => true
    | 0, 2 => true
    | 1, 0 => true
    | 1, 2 => true
    | 1, 3 => true
    | 1, 4 => true
    | 2, 0 => true
    | 2, 1 => true
    | 2, 3 => true
    | 2, 4 => true
    | 3, 1 => true
    | 3, 2 => true
    | 3, 6 => true
    | 4, 1 => true
    | 4, 2 => true
    | 4, 5 => true
    | 5, 4 => true
    | 6, 3 => true
    | _, _ => false

theorem solution : ¬ Audit.A1703.claim_1 := by
  intro h
  have hspec := h 7 counterG 0 1 2 (by decide) (by decide)
  have hcontra := hspec.2 (by decide)
  have hne : ¬ (Audit.A1703.aimBest counterG (Audit.A1703.aimUsesSide (0 : Fin 7) (1 : Fin 7) (2 : Fin 7)) = Audit.A1703.aimBest counterG (fun _ => true)) := by
    decide
  exact hne hcontra

end Sub.S1703h1
