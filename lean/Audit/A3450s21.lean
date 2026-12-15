import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s21

def IsMultilinearForm {m : ℕ} {X : Type} (κ : (Fin m → X → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin m) (F : Fin m → X → ℝ) (u v : X → ℝ) (a b : ℝ),
    κ (Function.update F i (fun x => a * u x + b * v x)) =
      a * κ (Function.update F i u) + b * κ (Function.update F i v)

def claim_1 : Prop :=
  ∀ (m : ℕ) (Ω X : Type) [Fintype Ω] [Nonempty Ω] [Fintype X]
    (f : Fin m → X → ℝ) (g : Fin m → Ω → X → ℝ),
    (∀ (i : Fin m) (x : X), f i x = (∑ ω : Ω, g i ω x) / (Fintype.card Ω : ℝ)) →
    ∀ (κ : (Fin m → X → ℝ) → ℝ), IsMultilinearForm κ →
      κ f = (∑ ω : Ω, κ (fun i => g i ω)) / (Fintype.card Ω : ℝ)

end Audit.A3450s21
