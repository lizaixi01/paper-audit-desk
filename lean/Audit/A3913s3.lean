import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s3

def deltaSet (n i : Nat) : Finset Nat :=
  Finset.Icc ((i - 1) * Nat.sqrt n + 1) (i * Nat.sqrt n)

def gFunc (n i : Nat) (H : Finset Nat) : Prop :=
  ∃ j : Nat, 2 * j ∈ deltaSet n i ∧ H ∩ deltaSet n i = {2 * j - 1, 2 * j}

def fFunc (n : Nat) (H : Finset Nat) : Prop :=
  ∀ i : Nat, 1 ≤ i → i ≤ Nat.sqrt n → gFunc n i H

def claim_1 : Prop :=
  ∀ n : Nat, (∃ m : Nat, n = m ^ 2 ∧ Even n) →
    ∃ Δ : Nat → Finset Nat,
    ∃ g : Nat → Finset Nat → Prop,
    ∃ f : Finset Nat → Prop,
      (∀ i : Nat, 1 ≤ i → i ≤ Nat.sqrt n →
        Δ i = Finset.Icc ((i - 1) * Nat.sqrt n + 1) (i * Nat.sqrt n)) ∧
      (∀ i : Nat, 1 ≤ i → i ≤ Nat.sqrt n → ∀ H : Finset Nat,
        (g i H ↔ ∃ j : Nat, 2 * j ∈ Δ i ∧ H ∩ Δ i = {2 * j - 1, 2 * j})) ∧
      (∀ H : Finset Nat,
        (f H ↔ ∀ i : Nat, 1 ≤ i → i ≤ Nat.sqrt n → g i H))

end Audit.A3913s3
