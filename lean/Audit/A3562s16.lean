import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s16

def IsGAP {G : Type*} [AddCommGroup G] (P : Set G) (r : ℕ) : Prop :=
  ∃ (a : G) (v : Fin r → G) (M : Fin r → ℤ),
    (∀ i, v i ≠ 0) ∧
    P = {x | ∃ m : Fin r → ℤ,
      (∀ i, -(M i) < 2 * m i ∧ 2 * m i < M i) ∧
      x = a + ∑ i, m i • v i}

def IsProperGAP {G : Type*} [AddCommGroup G] (P : Set G) (r : ℕ) : Prop :=
  ∃ (a : G) (v : Fin r → G) (M : Fin r → ℤ),
    (∀ i, v i ≠ 0) ∧
    P = {x | ∃ m : Fin r → ℤ,
      (∀ i, -(M i) < 2 * m i ∧ 2 * m i < M i) ∧
      x = a + ∑ i, m i • v i} ∧
    Function.Injective (fun m : Fin r → ℤ => ∑ i, m i • v i)

def claim_1 : Prop :=
  ∃ C : ℕ,
    ∀ (G : Type*) [AddCommGroup G] (r : ℕ) (P : Set G),
      IsGAP P r →
      (∀ x : G, x ≠ 0 →
        r ^ (C * r ^ 3) * P.ncard ≤ addOrderOf x) →
      ∃ (Q : Set G) (s : ℕ),
        s ≤ r ∧ IsProperGAP Q s ∧
        P ⊆ Q ∧
        Q.ncard ≤ r ^ (C * r ^ 3) * P.ncard

end Audit.A3562s16
