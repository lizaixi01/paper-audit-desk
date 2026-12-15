import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s16

def InBox {r : ℕ} (M : Fin r → ℤ) (m : Fin r → ℤ) : Prop :=
  ∀ j : Fin r, -(M j) < 2 * m j ∧ 2 * m j < M j

def GeneralizedArithmeticProgression
    (G : Type) [AddCommGroup G] {r : ℕ}
    (M : Fin r → ℤ) (a : G) (v : Fin r → G) : Set G :=
  {x | ∃ m : Fin r → ℤ, InBox M m ∧ x = a + ∑ j : Fin r, m j • v j}

def IsProperGeneralizedArithmeticProgression
    (G : Type) [AddCommGroup G] {r : ℕ}
    (M : Fin r → ℤ) (v : Fin r → G) : Prop :=
  ∀ m₁ m₂ : Fin r → ℤ, InBox M m₁ → InBox M m₂ →
    (∑ j : Fin r, m₁ j • v j) = (∑ j : Fin r, m₂ j • v j) → m₁ = m₂

def claim_1 : Prop :=
  ∃ C : ℕ,
    ∀ (G : Type) [AddCommGroup G] (r : ℕ)
      (M : Fin r → ℤ) (a : G) (v : Fin r → G),
      (∀ x : G, x ≠ 0 → ∀ m : ℕ, m ≠ 0 → m • x = 0 →
        r ^ (C * r ^ 3) * (GeneralizedArithmeticProgression G M a v).ncard ≤ m) →
      ∃ r' : ℕ, r' ≤ r ∧ ∃ (N : Fin r' → ℤ) (b : G) (w : Fin r' → G),
        IsProperGeneralizedArithmeticProgression G N w ∧
        GeneralizedArithmeticProgression G M a v ⊆
          GeneralizedArithmeticProgression G N b w ∧
        (GeneralizedArithmeticProgression G N b w).ncard ≤
          r ^ (C * r ^ 3) * (GeneralizedArithmeticProgression G M a v).ncard

end Audit.A3562s16
