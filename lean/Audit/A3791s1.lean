import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s1

open Finset
open scoped Classical

private noncomputable def encodedWeight {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (x : Fin k → F) : ℕ :=
  (univ.filter fun j => (C j ⬝ᵥ x) ≠ 0).card

def minimumWeight {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (d : ℕ) : Prop :=
  IsLeast {w : ℕ | ∃ x : Fin k → F, x ≠ 0 ∧ encodedWeight C x = w} d

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (J : Type) [Fintype J] [DecidableEq J]
    (k d : ℕ) (C : J → Fin k → F),
    Function.Injective C → Module.finrank F (Submodule.span F (Set.range C)) = k →
    0 < k → 0 < d → d ≤ Fintype.card J →
    (minimumWeight C d ↔ ∀ S : Finset (Fin k → F), S ⊆ univ.image C →
      Module.finrank F (Submodule.span F (S : Set (Fin k → F))) < k →
      S.card ≤ Fintype.card J - d)

end Audit.A3791s1
