import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s11

open scoped BigOperators

def Nparam (q : ℕ) : ℕ := Nat.factorial ((2 * q) ^ q)

abbrev cliqueIndex (r q : ℕ) : Type :=
  {Q : Finset (Fin (r + q)) // Q.card = q}

def initialR (r q : ℕ) : Finset (Fin (r + q)) :=
  Finset.univ.filter (fun i : Fin (r + q) => i.val < r)

def shadowQ (r q : ℕ) (Ψ : cliqueIndex r q → ℤ)
    (E : Finset (Fin (r + q))) : ℤ :=
  ∑ Q : cliqueIndex r q, if E ⊆ Q.1 then Ψ Q else 0

def absSumQ (r q : ℕ) (Ψ : cliqueIndex r q → ℤ) : ℕ :=
  ∑ Q : cliqueIndex r q, Int.natAbs (Ψ Q)

def claim_1 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q →
    ∃ Ψ : cliqueIndex r q → ℤ,
      (∀ E : Finset (Fin (r + q)), E.card = r →
        shadowQ r q Ψ E =
          if E = initialR r q then (Nparam q : ℤ) else 0) ∧
      absSumQ r q Ψ < (Nparam q) ^ 2

end Audit.A3551s11
