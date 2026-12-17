import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5820s2

open scoped BigOperators

private def matSymm {m : ℕ} (M : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, M i j = M j i

private def matIdemp {m : ℕ} (M : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, ∑ k : Fin m, M i k * M k j = M i j

private noncomputable def matTrace {m : ℕ} (M : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, M i i

private noncomputable def frobSq {m : ℕ} (M : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2

private noncomputable def matSub {m : ℕ} (A B : Fin m → Fin m → ℝ) : Fin m → Fin m → ℝ :=
  fun i j => A i j - B i j

private noncomputable def detrace (m n : ℕ) (P : Fin m → Fin m → ℝ) : Fin m → Fin m → ℝ :=
  fun i j => P i j - if i = j then (n : ℝ) / (m : ℝ) else 0

private def isOrthProj (m n : ℕ) (P : Fin m → Fin m → ℝ) : Prop :=
  matSymm P ∧ matIdemp P ∧ matTrace P = (n : ℝ)

private noncomputable def chordalDistSq {m : ℕ} (n : ℕ) (P Q : Fin m → Fin m → ℝ) : ℝ :=
  (n : ℝ) - ∑ i : Fin m, ∑ j : Fin m, P i j * Q j i

def claim_1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → n ≤ m →
    let D : ℕ := m * (m + 1) / 2 - 1
    let r : ℝ := Real.sqrt ((n : ℝ) * ((m : ℝ) - (n : ℝ)) / (n : ℝ))
    (∀ P : Fin m → Fin m → ℝ, isOrthProj m n P →
      matSymm (detrace m n P) ∧
      matTrace (detrace m n P) = 0 ∧
      Real.sqrt (frobSq (detrace m n P)) = r) ∧
    (∀ P Q : Fin m → Fin m → ℝ, isOrthProj m n P → isOrthProj m n Q →
      Real.sqrt (chordalDistSq n P Q) =
        (1 / Real.sqrt 2) * Real.sqrt (frobSq (matSub P Q))) ∧
    (∀ P Q : Fin m → Fin m → ℝ, isOrthProj m n P → isOrthProj m n Q →
      detrace m n P = detrace m n Q → P = Q) ∧
    (D = Nat.choose (m + 1) 2 - 1)

end Audit.A5820s2
