import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s16

def cycleMultiset (n : ℕ) (σ : Equiv.Perm (Fin n)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (n - σ.support.card) 1

def SymP (n : ℕ) (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (p.parts.count i) * Nat.factorial (p.parts.count i)

def classCard (n : ℕ) (p : Nat.Partition n) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => cycleMultiset n σ = p.parts)).card

def Z2 (n : ℕ) (p : Nat.Partition n) : ℂ :=
  ((Finset.univ.filter
    (fun γ : Equiv.Perm (Fin n) => cycleMultiset n (γ ^ 2) = p.parts)).card : ℂ)

def gdelta (n : ℕ) (g : Equiv.Perm (Fin n)) : ℂ :=
  if g = 1 then 1 else 0

def S321 (n : ℕ) : ℂ :=
  ∑ γ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
    gdelta n (γ ^ 2 * σ * (γ ^ 2)⁻¹ * σ⁻¹)

def claim_1 : Prop :=
  ∀ n : ℕ,
    S321 n = (1 / (Nat.factorial n : ℂ)) *
      ∑ p : Nat.Partition n, Z2 n p * (SymP n p : ℂ)

end Audit.A3132s16
