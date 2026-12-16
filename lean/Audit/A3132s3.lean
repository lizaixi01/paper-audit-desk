import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s3

def cycCount (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if i = 1 then (Finset.univ.filter (fun x : Fin n => σ x = x)).card
  else (Equiv.Perm.cycleType σ).count i

def symFactor (n : ℕ) (p : ℕ → ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ p i * Nat.factorial (p i)

def conjClassCycleType (n : ℕ) (p : ℕ → ℕ) : Set (Equiv.Perm (Fin n)) :=
  {τ : Equiv.Perm (Fin n) | ∀ i, cycCount n τ i = p i}

def claim_1 : Prop :=
  ∀ (n : ℕ) (p : ℕ → ℕ),
    (∑ i ∈ Finset.Icc 1 n, i * p i) = n →
    (∀ i, i ∉ Finset.Icc 1 n → p i = 0) →
    ∀ σ ∈ conjClassCycleType n p,
      (conjClassCycleType n p).ncard = Nat.factorial n / symFactor n p ∧
      Set.ncard {γ : Equiv.Perm (Fin n) | γ * σ = σ * γ} = symFactor n p

end Audit.A3132s3
