import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4552s2

variable {K : Type} [Field K]

def transports (σ : K ≃+* K) (τ : RatFunc K ≃+* RatFunc K) (a b : K) : Prop :=
  (∀ c : K, τ (RatFunc.C c) = RatFunc.C (σ c)) ∧
    τ RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b

def sameConstants (σ : K ≃+* K) (τ : RatFunc K ≃+* RatFunc K) : Prop :=
  {z | τ z = z} = RatFunc.C '' {c | σ c = c}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (σ : F ≃+* F) (a b : F), a ≠ 0 →
    ∀ τ : RatFunc F ≃+* RatFunc F, transports σ τ a b →
      (a = 1 → (sameConstants σ τ ↔ ¬∃ g : F, σ g = g + b)) ∧
      (b = 0 → (sameConstants σ τ ↔ ¬∃ g : F, g ≠ 0 ∧ ∃ r : ℕ, 0 < r ∧ σ g = a^r * g))

end Audit.A4552s2
