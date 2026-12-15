import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s19

def graphG (k : ℕ) : SimpleGraph (Fin (5 * k)) :=
  SimpleGraph.fromRel (fun a b =>
    ((a : ℕ) / 5 = (b : ℕ) / 5 ∧
      (((a : ℕ) % 5 = 0 ∧ (b : ℕ) % 5 = 1) ∨
       ((a : ℕ) % 5 = 1 ∧ (b : ℕ) % 5 = 0) ∨
       ((a : ℕ) % 5 = 1 ∧ (b : ℕ) % 5 = 3) ∨
       ((a : ℕ) % 5 = 3 ∧ (b : ℕ) % 5 = 1) ∨
       ((a : ℕ) % 5 = 3 ∧ (b : ℕ) % 5 = 4) ∨
       ((a : ℕ) % 5 = 4 ∧ (b : ℕ) % 5 = 3) ∨
       ((a : ℕ) % 5 = 4 ∧ (b : ℕ) % 5 = 2) ∨
       ((a : ℕ) % 5 = 2 ∧ (b : ℕ) % 5 = 4) ∨
       ((a : ℕ) % 5 = 2 ∧ (b : ℕ) % 5 = 0) ∨
       ((a : ℕ) % 5 = 0 ∧ (b : ℕ) % 5 = 2))) ∨
    ((a : ℕ) / 5 + 1 = (b : ℕ) / 5 ∧ (a : ℕ) % 5 = 4 ∧ (b : ℕ) % 5 = 0) ∨
    ((b : ℕ) / 5 + 1 = (a : ℕ) / 5 ∧ (b : ℕ) % 5 = 4 ∧ (a : ℕ) % 5 = 0))

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (graphG k).Connected ∧ Fintype.card (Fin (5 * k)) = k

end Audit.A3461s19
