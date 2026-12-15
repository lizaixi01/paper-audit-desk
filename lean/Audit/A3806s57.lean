import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s57

def supp {F : Type} [Field F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def CanonicalCode {F : Type} [Field F] [DecidableEq F] (k r d n : ℕ)
    (c : Fin n → (Fin k → F)) : Prop :=
  ∃ (c' : Fin (k / r) → (Fin k → F)) (c'' : Fin (d - 2) → (Fin k → F)),
    (∀ j, (supp (c' j)).card = r) ∧
    (∀ i j, i ≠ j → Disjoint (supp (c' i)) (supp (c' j))) ∧
    (∀ m : Fin k, ∃ j, m ∈ supp (c' j)) ∧
    (∀ j, (supp (c'' j)).card = k) ∧
    (∀ i : Fin n,
      (∃ m : Fin k, c i = Pi.single m 1) ∨
      (∃ j, c i = c' j) ∨
      (∃ j, c i = c'' j)) ∧
    (∀ m : Fin k, ∃ i : Fin n, c i = Pi.single m 1) ∧
    (∀ j : Fin (k / r), ∃ i : Fin n, c i = c' j) ∧
    (∀ j : Fin (d - 2), ∃ i : Fin n, c i = c'' j)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (k r d n : ℕ),
    r ∣ k → 0 < r → r < k → n = k + k / r + (d - 2) →
    ∀ c : Fin n → (Fin k → F), CanonicalCode k r d n c → r < d + 3

end Audit.A3806s57
