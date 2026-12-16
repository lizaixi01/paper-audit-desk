import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s13

open BigOperators

noncomputable def KL {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def Fstar {n : ℕ} (τ : ℝ) (a : Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun z : Fin n → ℝ => ∑ i : Fin n, z i * u i - τ * KL z a))

noncomputable def Gstar {n : ℕ} (τ : ℝ) (b : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun x : Fin n → ℝ => ∑ i : Fin n, x i * v i - τ * KL x b))

noncomputable def FstarClosed {n : ℕ} (τ : ℝ) (a : Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  τ * ∑ i : Fin n, Real.exp (u i / τ) * a i - ∑ i : Fin n, a i

noncomputable def GstarClosed {n : ℕ} (τ : ℝ) (b : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  τ * ∑ i : Fin n, Real.exp (v i / τ) * b i - ∑ i : Fin n, b i

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (a b : Fin n → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      ∀ (τ : ℝ), 0 < τ →
        (∀ u : Fin n → ℝ,
          IsGreatest
            (Set.range (fun z : Fin n → ℝ => ∑ i : Fin n, z i * u i - τ * KL z a))
            (FstarClosed τ a u) ∧
          Fstar τ a u = FstarClosed τ a u) ∧
        (∀ v : Fin n → ℝ,
          IsGreatest
            (Set.range (fun x : Fin n → ℝ => ∑ i : Fin n, x i * v i - τ * KL x b))
            (GstarClosed τ b v) ∧
          Gstar τ b v = GstarClosed τ b v)

end Audit.A2710s13
