import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s7

def differential {F : Type} [Field F] [Fintype F] [DecidableEq F] (k q : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter (fun x : F => (x+1)^(k*(q-1))-x^(k*(q-1)) = b)).card

def multiplicity {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (k q i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => differential k q b = i)).card

def localAPN {F : Type} [Field F] [Fintype F] [DecidableEq F] (k q : ℕ) : Prop :=
  (∃ b : F, b ∉ (⊥ : Subfield F) ∧ differential k q b = 2) ∧
  ∀ b : F, b ∉ (⊥ : Subfield F) → differential k q b ≤ 2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p m k : ℕ), Nat.Prime p → Odd p → 0 < m → 0 < k → Nat.Coprime k (p^m+1) →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = (p^m)^2 →
    let q := p^m
    let ω := multiplicity (F := F) k q
    (q % 3 = 2 →
      ω 0 = (q^2-1)/2-(q-1) ∧ ω 1 = 3*(q-1) ∧ ω 2 = (q^2-1)/2-2*q ∧
      ω 3 = 2 ∧ ω (q-2) = 1 ∧
      ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ q-2 → ω i = 0) ∧
    (q % 3 ≠ 2 →
      ω 0 = (q^2-1)/2-(q+1) ∧ ω 1 = 3*q-1 ∧ ω 2 = (q^2-1)/2-2*(q-1) ∧
      ω (q-2) = 1 ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ q-2 → ω i = 0) ∧
    localAPN (F := F) k q

end Audit.A3394s7
