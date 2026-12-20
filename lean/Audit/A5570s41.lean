import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5570s41

-- A complete lattice is a frame exactly when meet with each element
-- admits a right adjoint. Here h is this Heyting implication.
def back41 {Q : Type} [CompleteLattice Q] (h : Q → Q → Q) (p q b : Q) : Prop :=
  p ⊔ q ≤ b ∧ h (h b p) p = b ∧ h (h b q) q = b

-- In a frame the diagonals p -> q are precisely the elements below
-- p and q. The identity at p in either quantaloid is p itself, so the
-- arrow and object maps agree on identities by construction.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (h : Q → Q → Q),
    (∀ x y z, x ⊓ y ≤ z ↔ y ≤ h x z) →
    let n := fun a => h a ⊥
    (∀ p q b, back41 h p q b → n b ≤ n p ⊓ n q) ∧
    (∀ p q r b c, back41 h p q b → back41 h q r c →
      n (h (h c q) b) = h (n q) (n c) ⊓ n b) ∧
    (∀ p q (S : Set Q), (∀ b ∈ S, back41 h p q b) →
      n (sInf S) = sSup (n '' S))

end Audit.A5570s41
