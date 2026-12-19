import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8152

open scoped Classical BigOperators

noncomputable def mono {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) : ZMod 2 :=
  ∏ i ∈ S, x i

noncomputable def monomialCode {m : ℕ} (I : Finset (Finset (Fin m))) :
    Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun S : I => mono (S : Finset (Fin m))))

def claim_1 : Prop :=
  ∀ (m : ℕ) (I : Finset (Finset (Fin m))),
    Module.finrank (ZMod 2) (monomialCode I) = I.card

end Audit.A8152
