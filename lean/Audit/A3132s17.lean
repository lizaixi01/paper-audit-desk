import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s17

open Equiv

def gdelta {n : ℕ} (g : Perm (Fin n)) : ℚ :=
  if g = 1 then 1 else 0

def symFactor {n : ℕ} (p : Nat.Partition n) : ℚ :=
  ∏ i ∈ Finset.range n, ((i + 1 : ℚ) ^ (Multiset.count (i + 1) p.parts) * (Nat.factorial (Multiset.count (i + 1) p.parts) : ℚ))

def paperCycleType {n : ℕ} (σ : Perm (Fin n)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1

def zFactor (k : ℕ) {n : ℕ} (p : Nat.Partition n) : ℚ :=
  ∑ γ : Perm (Fin n), if paperCycleType (γ ^ k) = p.parts then 1 else 0

def claim_1 : Prop :=
  ∀ n : ℕ,
    ((1 : ℚ) / (Nat.factorial n : ℚ) *
      ∑ γ : Perm (Fin n), ∑ σ : Perm (Fin n), gdelta (γ ^ 3 * σ ^ 3) =
      (1 : ℚ) / ((Nat.factorial n : ℚ) * (Nat.factorial n : ℚ)) *
        ∑ p : Nat.Partition n, (zFactor 3 p) ^ 2 * symFactor p) ∧
    ((1 : ℚ) / (Nat.factorial n : ℚ) *
      ∑ γ : Perm (Fin n), ∑ σ : Perm (Fin n), gdelta (γ ^ 3 * σ * (γ ^ 3)⁻¹ * σ⁻¹) =
      (1 : ℚ) / (Nat.factorial n : ℚ) *
        ∑ p : Nat.Partition n, zFactor 3 p * symFactor p) ∧
    ((1 : ℚ) / (Nat.factorial n : ℚ) *
      ∑ γ : Perm (Fin n), ∑ σ₁ : Perm (Fin n), ∑ σ₂ : Perm (Fin n),
        gdelta (σ₁ ^ 2 * γ ^ 2) * gdelta (γ ^ 2 * σ₂ * (γ ^ 2)⁻¹ * σ₂⁻¹) =
      (1 : ℚ) / ((Nat.factorial n : ℚ) * (Nat.factorial n : ℚ)) *
        ∑ p : Nat.Partition n, (zFactor 2 p) ^ 2 * (symFactor p) ^ 2)

end Audit.A3132s17
