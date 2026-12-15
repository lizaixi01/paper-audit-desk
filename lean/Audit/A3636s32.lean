import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s32

noncomputable def parity (r : Nat) : Nat := if Even r then 0 else 1

noncomputable def adjTerm (m n r₁ r₂ i j : Nat) : ℝ :=
  2 * (Real.cos ((2 * (i : ℤ) - (parity r₁ : ℤ)) * Real.pi / (m : ℤ)) +
    Real.cos ((2 * (j : ℤ) - (parity r₂ : ℤ)) * Real.pi / (n : ℤ)) - 1)

noncomputable def lapTerm (m n r₁ r₂ i j : Nat) : ℝ :=
  8 - 2 * (Real.cos ((2 * (i : ℤ) - (parity r₁ : ℤ)) * Real.pi / (m : ℤ)) +
    Real.cos ((2 * (j : ℤ) - (parity r₂ : ℤ)) * Real.pi / (n : ℤ)))

noncomputable def adjList (m n r₁ r₂ : Nat) : List ℝ :=
  (List.ofFn fun i : Fin m =>
    List.ofFn fun j : Fin n => adjTerm m n r₁ r₂ (i.val + 1) (j.val + 1)).flatten ++
  List.replicate (m * n) 2

noncomputable def lapList (m n r₁ r₂ : Nat) : List ℝ :=
  (List.ofFn fun i : Fin m =>
    List.ofFn fun j : Fin n => lapTerm m n r₁ r₂ (i.val + 1) (j.val + 1)).flatten ++
  List.replicate (m * n) 4

noncomputable def energyValue (m n r₁ r₂ : Nat) : ℝ :=
  4 * (m : ℝ) * (n : ℝ) +
    2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
      |adjTerm m n r₁ r₂ i j|

def claim_1 : Prop :=
  ∀ (m n r₁ r₂ : Nat),
    0 ≤ r₁ → r₁ ≤ m → 0 ≤ r₂ → r₂ ≤ n →
    (∀ (i j : Nat), 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      (Even r₁ → Even r₂ → i = m → j = n → adjTerm m n r₁ r₂ i j = 2) ∧
      (¬(Even r₁ ∧ Even r₂ ∧ i = m ∧ j = n) → adjTerm m n r₁ r₂ i j < 2)) ∧
    (∀ (i j : Nat), 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      (Even r₁ → Even r₂ → i = m → j = n → lapTerm m n r₁ r₂ i j = 4) ∧
      (¬(Even r₁ ∧ Even r₂ ∧ i = m ∧ j = n) → lapTerm m n r₁ r₂ i j > 4)) ∧
    adjList m n r₁ r₂ =
      (List.ofFn fun i : Fin m =>
        List.ofFn fun j : Fin n => adjTerm m n r₁ r₂ (i.val + 1) (j.val + 1)).flatten ++
      List.replicate (m * n) 2 ∧
    lapList m n r₁ r₂ =
      (List.ofFn fun i : Fin m =>
        List.ofFn fun j : Fin n => lapTerm m n r₁ r₂ (i.val + 1) (j.val + 1)).flatten ++
      List.replicate (m * n) 4 ∧
    energyValue m n r₁ r₂ =
      4 * (m : ℝ) * (n : ℝ) +
        2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n,
          |Real.cos ((2 * (i : ℤ) - (parity r₁ : ℤ)) * Real.pi / (m : ℤ)) +
            Real.cos ((2 * (j : ℤ) - (parity r₂ : ℤ)) * Real.pi / (n : ℤ)) - 1|

end Audit.A3636s32
