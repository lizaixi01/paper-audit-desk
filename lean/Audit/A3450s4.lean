import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s4

def is_norm {X : Type} (n : (X → ℝ) → ℝ) : Prop :=
  (∀ f : X → ℝ, 0 ≤ n f) ∧
  (∀ f : X → ℝ, n f = 0 ↔ f = 0) ∧
  (∀ (a : ℝ) (f : X → ℝ), n (fun x => a * f x) = |a| * n f) ∧
  (∀ f g : X → ℝ, n (fun x => f x + g x) ≤ n f + n g)

noncomputable def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, f x

noncomputable def ip {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  avg (fun x : X => f x * g x)

noncomputable def dual_norm {X : Type} [Fintype X] (n : (X → ℝ) → ℝ) (φ : X → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ f : X → ℝ, n f ≤ 1 ∧ t = |ip f φ|}

noncomputable def max_family {X : Type} (r : ℕ) (φ : Fin r → X → ℝ) (x : X) : ℝ :=
  sSup {t : ℝ | ∃ i : Fin r, t = φ i x}

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] (ε η : ℝ) (r : ℕ),
    0 < ε →
    0 < η →
    0 < r →
    ∀ (μ ν : X → ℝ) (n : (X → ℝ) → ℝ),
      (∀ x : X, 0 ≤ μ x) →
      (∀ x : X, 0 ≤ ν x) →
      is_norm n →
      (∀ (φ : Fin r → X → ℝ),
        (∀ i : Fin r, dual_norm n (φ i) ≤ η⁻¹) →
        ip (fun x : X => μ x - ν x) (fun x : X => max (max_family r φ x) 0) ≤ ε) →
      ∀ (f : Fin r → X → ℝ),
        (∀ i : Fin r, ∀ x : X, 0 ≤ f i x) →
        (∀ x : X, (∑ i : Fin r, f i x) ≤ μ x) →
        ∃ (g : Fin r → X → ℝ),
          (∀ i : Fin r, ∀ x : X, 0 ≤ g i x) ∧
          (∀ x : X, (∑ i : Fin r, g i x) ≤ ν x) ∧
          (∀ i : Fin r, n (fun x : X => (1 + ε)⁻¹ * (f i x) - g i x) ≤ η)

end Audit.A3450s4
