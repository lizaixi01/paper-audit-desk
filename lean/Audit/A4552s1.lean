import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4552s1

variable {K : Type} [Field K]

def transports (σ : K ≃+* K) (τ : RatFunc K ≃+* RatFunc K) (a b : K) : Prop :=
  (∀ c : K, τ (RatFunc.C c) = RatFunc.C (σ c)) ∧
    τ RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b

def expands (σ : K ≃+* K) (τ : RatFunc K ≃+* RatFunc K) (a b : K) :=
  (∀ (n : ℕ) (u : ℕ → K),
    τ (∑ i ∈ Finset.range (n+1), RatFunc.C (u i) * RatFunc.X^i) =
      ∑ i ∈ Finset.range (n+1), RatFunc.C (σ (u i)) * (RatFunc.C a * RatFunc.X + RatFunc.C b)^i) ∧
  (∀ p q : Polynomial K, q ≠ 0 →
    τ (algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q) =
      τ (algebraMap (Polynomial K) (RatFunc K) p) / τ (algebraMap (Polynomial K) (RatFunc K) q))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (σ : F ≃+* F) (a b : F), a ≠ 0 →
    (∃! τ, transports σ τ a b) ∧ ∀ τ, transports σ τ a b → expands σ τ a b

end Audit.A4552s1
