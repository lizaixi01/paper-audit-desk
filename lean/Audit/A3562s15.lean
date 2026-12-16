import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s15

noncomputable def dotp {G : Type*} [AddCommGroup G] {d : ℕ}
    (n : Fin d → ℤ) (v : Fin d → G) : G :=
  ∑ i, n i • v i

noncomputable def boxp {d : ℕ} (N : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {n | ∀ i, 0 ≤ n i ∧ n i ≤ N i}

noncomputable def progImage {G : Type*} [AddCommGroup G] {d : ℕ}
    (a : G) (N : Fin d → ℤ) (v : Fin d → G) : Set G :=
  {x | ∃ n : Fin d → ℤ, n ∈ boxp N ∧ x = a + dotp n v}

def isProgression (G : Type*) [AddCommGroup G] (d : ℕ) (P : Set G) : Prop :=
  ∃ (a : G) (N : Fin d → ℤ) (v : Fin d → G),
    (∀ i, 0 < N i) ∧ P = progImage a N v

def isProperProgression (G : Type*) [AddCommGroup G] (d : ℕ) (P : Set G) : Prop :=
  ∃ (a : G) (N : Fin d → ℤ) (v : Fin d → G),
    (∀ i, 0 < N i) ∧ P = progImage a N v ∧
    Set.InjOn (fun n : Fin d → ℤ => dotp n v) (boxp N)

def isSymmetricSet {G : Type*} [AddCommGroup G] (P : Set G) : Prop :=
  {x : G | -x ∈ P} = P

def claim_1 : Prop :=
  ∃ C₀ : ℝ, ∀ (G : Type*) [AddCommGroup G] (d : ℕ) (P : Set G),
    isProgression G d P →
    isSymmetricSet P →
    (∀ x : G, x ≠ 0 →
      addOrderOf x = 0 ∨
      (d : ℝ) ^ (C₀ * (d : ℝ) ^ 3) * (P.ncard : ℝ) ≤ (addOrderOf x : ℝ)) →
    ∃ Q : Set G,
      (∃ d' : ℕ, d' ≤ d ∧ isProperProgression G d' Q) ∧
      isSymmetricSet Q ∧
      P ⊆ Q ∧
      (Q.ncard : ℝ) ≤ (d : ℝ) ^ (C₀ * (d : ℝ) ^ 3) * (P.ncard : ℝ)

end Audit.A3562s15
