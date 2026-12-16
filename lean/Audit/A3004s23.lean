import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s23

def barT (t : ℚ) : ℚ := 1 - t

def epsAct (e : ℤ) (t : ℚ) : ℚ := if e = -1 then 1 - t else t

def signedAct3 (f : (Fin 3 → ℚ) → ℚ) (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (x : Fin 3 → ℚ) : ℚ :=
  f (fun i => epsAct (ε (σ i)) (x (σ i)))

def prodSix (x : Fin 3 → ℚ) : ℚ :=
  (1 - x 0 * barT (x 1)) * (1 - barT (x 0) * barT (x 1)) *
  (1 - x 0 * barT (x 2)) * (1 - barT (x 0) * barT (x 2)) *
  (1 - x 1 * barT (x 2)) * (1 - barT (x 1) * barT (x 2))

def claim_1 : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ),
    (∀ i, ε i = 1 ∨ ε i = -1) →
    ∀ x₂ : ℚ, x₂ ≠ 0 → barT x₂ ≠ 0 →
      signedAct3 prodSix σ ε ![x₂⁻¹, x₂, (barT x₂)⁻¹] = 0

end Audit.A3004s23
