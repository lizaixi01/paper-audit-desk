import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s14

open scoped Classical

noncomputable def edgeColourCount {n : ℕ} {C : Type} (c : Fin n × Fin n → C) (a : C) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => e.1 < e.2 ∧ c e = a)).card

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (C : Type) (c : Fin n × Fin n → C),
    (∀ a : C, (∃ u v : Fin n, u < v ∧ c (u,v) = a) →
      2 * edgeColourCount c a + 2 ≤ n) →
    ∃ p : Fin (n - 1 + 1) → Fin n, Function.Injective p ∧
      ∃ a : C, ∀ i j : Fin (n - 1 + 1), i.val + 1 = j.val →
        c (min (p i) (p j), max (p i) (p j)) = a

end Audit.A2924s14
