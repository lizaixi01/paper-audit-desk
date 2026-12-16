import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s5

def claim_1 : Prop :=
  ∀ (Γ : Type) [LinearOrder Γ] (hashSym dollarSym : Γ),
    hashSym ≠ dollarSym →
    ∀ (w : ℕ), 1 ≤ w →
    ∀ (T : List Γ), (∀ c ∈ T, hashSym < c ∧ dollarSym < c) →
    let n : ℕ := T.length
    let seq1 : Fin (n + 1) → List Γ := fun i =>
      if i.val < n then T.drop i.val ++ List.replicate w dollarSym
      else hashSym :: (T ++ List.replicate w dollarSym)
    let T' : List Γ := T ++ [dollarSym]
    let seq2 : Fin (n + 1) → List Γ := fun i => T'.drop i.val
    ∀ (π : Equiv.Perm (Fin (n + 1))),
      (∀ i j : Fin (n + 1), i < j → List.Lex (fun a b : Γ => a < b) (seq1 (π i)) (seq1 (π j))) →
      (∀ i j : Fin (n + 1), i < j → List.Lex (fun a b : Γ => a < b) (seq2 (π i)) (seq2 (π j)))

end Audit.A3499s5
