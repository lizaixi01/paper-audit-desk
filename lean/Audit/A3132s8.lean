import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s8

noncomputable def groupDelta (n : ℕ) (g : Equiv.Perm (Fin n)) : ℝ :=
  if g = 1 then 1 else 0

noncomputable def SymPart (n : ℕ) (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * Nat.factorial (p.parts.count i)

noncomputable def Z3sc (n : ℕ) : ℝ :=
  (1 / ((Nat.factorial 3 : ℝ) ^ 2 * (Nat.factorial n : ℝ) ^ 2)) *
    ∑ γ1 : Equiv.Perm (Fin n), ∑ γ2 : Equiv.Perm (Fin n),
      ∑ σ : Fin 3 → Equiv.Perm (Fin n),
        ∑ α : Equiv.Perm (Fin 3), ∑ β : Equiv.Perm (Fin 3),
          groupDelta n (γ1 * σ (α 0) * γ2 * (σ (β 0))⁻¹) *
          groupDelta n (γ1 * σ (α 1) * γ2 * (σ (β 1))⁻¹) *
          groupDelta n (γ1 * σ (α 2) * γ2 * (σ (β 2))⁻¹)

def claim_1 : Prop :=
  ∀ n : ℕ, Z3sc n =
    (1 / (6 * (Nat.factorial n : ℝ))) *
      ∑ p : Nat.Partition n, (SymPart n p : ℝ)
    + (1 / (2 * (Nat.factorial n : ℝ))) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        groupDelta n (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)
    + (1 / (3 * (Nat.factorial n : ℝ))) *
      ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        groupDelta n (γ ^ 3 * σ ^ 3)

end Audit.A3132s8
