import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s20

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (n : ℕ) (hn : 2 ≤ n) (hne : Even n)
  (hV : Fintype.card V = n)
  (E : ℕ → V → V → Prop)
  [∀ i : ℕ, ∀ u : V, DecidablePred (E i u)]
  (hSym : ∀ i : ℕ, ∀ u v : V, E i u v ↔ E i v u)
  (hIrref : ∀ i : ℕ, ∀ u : V, ¬ E i u u)
  (hDeg : ∀ i : ℕ, ∀ u : V, (n / 2 : ℤ) ≤ (Finset.univ.filter (fun v => E i u v)).card)
  (ℓ : ℕ) (hℓ : ℓ < n / 2)
  (M : Finset (V × V))
  (hM : M.card = ℓ)
  (hMatch : ∀ (p q : V × V), p ∈ M → q ∈ M → p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
  (phi : V × V → ℕ)
  (hphi : ∀ p ∈ M, 1 ≤ phi p ∧ phi p ≤ n / 2)
  (hphi_inj : Set.InjOn phi (M : Set (V × V)))
  (hphi_E : ∀ p ∈ M, E (phi p) p.1 p.2)
  (hmiss1 : ∀ p ∈ M, phi p ≠ 1)
  (hmiss2 : ∀ p ∈ M, phi p ≠ 2)
  (x x' : V)
  (hx : ∀ p ∈ M, p.1 ≠ x ∧ p.2 ≠ x)
  (hx' : ∀ p ∈ M, p.1 ≠ x' ∧ p.2 ≠ x')
  (hxx' : x ≠ x')
  (y y' : V) (hyy' : (y, y') ∈ M)
  (w1 : Prop) [Decidable w1] (hw1 : w1 ↔ E 1 x y)
  (w2 : Prop) [Decidable w2] (hw2 : w2 ↔ E 1 x y')
  (w3 : Prop) [Decidable w3] (hw3 : w3 ↔ E 2 x' y)
  (w4 : Prop) [Decidable w4] (hw4 : w4 ↔ E 2 x' y')
  (hwt : (if w1 then 1 else 0) + (if w2 then 1 else 0) +
         (if w3 then 1 else 0) + (if w4 then 1 else 0) ≥ 3),
  (E 1 x y ∧ E 2 x' y') ∨ (E 1 x y' ∧ E 2 x' y)

end Audit.A2897s20
