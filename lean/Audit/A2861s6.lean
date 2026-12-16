import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s6

def claim_1 : Prop :=
  ∀ (I J : Type*) (U : Ultrafilter I) (V : Ultrafilter J),
    ∃ W : Ultrafilter (I × J),
      ∀ X : Set (I × J),
        X ∈ W ↔ {i : I | {j : J | (i, j) ∈ X} ∈ V} ∈ U

end Audit.A2861s6
