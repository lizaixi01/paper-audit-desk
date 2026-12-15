import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s8

def vecL1 {m : ℕ} (x : Fin m → ℝ) : ℝ := ∑ i, |x i|

def Compressible {m : ℕ} (s B : ℝ) (x : Fin m → ℝ) : Prop :=
  ∃ p : Equiv.Perm (Fin m),
    (∀ i j : Fin m, i ≤ j → |x (p i)| ≤ |x (p j)|) ∧
    (∀ k : Fin m, |x (p k)| ≤ B * (((k : ℕ) + 1 : ℕ) : ℝ) ^ (-s))

def claim_1 : Prop :=
  ∀ (m K : ℕ) (F : Matrix (Fin K) (Fin m) ℝ)
    (y : Fin K → ℝ) (α : Fin m → ℝ)
    (s B : ℝ) (S : ℕ) (δ θ θ' : ℝ),
    F.mulVec α = y →
    s ≥ 1 →
    S ≤ K →
    δ + 2 * θ + θ' < 1 →
    IsMinOn (vecL1 : (Fin m → ℝ) → ℝ)
      {z | F.mulVec z = y} α →
    ∃ C : ℝ, 0 < C ∧
      (⨆ x : {x : Fin m → ℝ // Compressible s B x},
        ‖x.1 - α‖) ≤
        C * (((K : ℝ) / (S : ℝ)) ^ (-(s - 1 / 2)))

end Audit.A3696s8
