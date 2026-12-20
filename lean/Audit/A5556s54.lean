import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5556s54

def quant54 {Q : Type} [CompleteLattice Q] (m : Q → Q → Q) (k : Q) : Prop :=
  (∀ p q, m p q = m q p) ∧
  (∀ p q r, m (m p q) r = m p (m q r)) ∧
  (∀ p, m k p = p) ∧
  ∀ p (S : Set Q), m p (sSup S) = sSup (m p '' S)

noncomputable def imp54 {Q : Type} [CompleteLattice Q] (m : Q → Q → Q) (p q : Q) : Q :=
  sSup {r | m p r ≤ q}

-- Complete Q-lattices are separated and cocomplete. Tensor representatives
-- are specified by their outgoing hom values.
def lattice54 {Q X : Type} [CompleteLattice Q] (m : Q → Q → Q) (k : Q)
    (d : X → X → Q) (t : Q → X → X) : Prop :=
  (∀ x, k ≤ d x x) ∧
  (∀ x y z, m (d y z) (d x y) ≤ d x z) ∧
  (∀ x y, k ≤ d x y → k ≤ d y x → x = y) ∧
  (∀ w : X → Q, (∀ x y, m (w y) (d x y) ≤ w x) →
    ∃ a, ∀ y, d a y = ⨅ x, imp54 m (w x) (d x y)) ∧
  ∀ r x y, d (t r x) y = imp54 m r (d x y)

-- Item (iii) on tensors, retaining the equality in the article.
def claim_1 : Prop :=
  ∀ (Q : Type) [CompleteLattice Q] (m : Q → Q → Q) (k : Q), quant54 m k →
  ∀ (X Y : Type) (d : X → X → Q) (e : Y → Y → Q)
    (s : Q → X → X) (t : Q → Y → Y), lattice54 m k d s → lattice54 m k e t →
  ∀ f : X → Y, (∀ x y, d x y ≤ e (f x) (f y)) ↔
    (∀ x y, k ≤ d x y → k ≤ e (f x) (f y)) ∧
    (∀ x r, t r (f x) = f (s r x))

end Audit.A5556s54
