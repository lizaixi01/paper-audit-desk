import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s9

open Finset
open scoped Classical

private noncomputable def encodedWeight {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (x : Fin k → F) : ℕ :=
  (univ.filter fun j => (C j ⬝ᵥ x) ≠ 0).card

def minimumWeight {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (d : ℕ) : Prop :=
  IsLeast {w : ℕ | ∃ x : Fin k → F, x ≠ 0 ∧ encodedWeight C x = w} d

def repairs {F J : Type} [Field F] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (S : Finset J) : Prop :=
  j ∉ S ∧ C j ∈ Submodule.span F (C '' (S : Set J))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (J : Type) [Fintype J] [DecidableEq J]
    (k r d : ℕ) (C : J → Fin k → F),
    Function.Injective C → 0 < k → Module.finrank F (Submodule.span F (Set.range C)) = k →
    minimumWeight C d → 0 < r → 2 < d → d < r + 3 → r ∣ k →
    Fintype.card J + 2 = k + k / r + d →
    ∃ j, ∀ S : Finset J, repairs C j S → r < S.card

end Audit.A3806s9
