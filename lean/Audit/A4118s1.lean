import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4118s1

open Finset
open scoped Classical

noncomputable def neighborSet {L R : Type} [Fintype R]
    (edge : L → R → Prop) (S : Finset L) : Finset R :=
  univ.filter (fun y => ∃ x ∈ S, edge x y)

def claim_1 : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R], Fintype.card L ≤ Fintype.card R →
    ∀ edge : L → R → Prop,
      (∃ m : L → R, Function.Injective m ∧ ∀ x, edge x (m x)) ↔
      ∀ S : Finset L, S.card ≤ (neighborSet edge S).card

end Audit.A4118s1
