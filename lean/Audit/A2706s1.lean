import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s1

def IsQSteinerSystem (F : Type) [Field F] (n t k : ℕ)
    (S : Set (Submodule F (Fin n → F))) : Prop :=
  (∀ W ∈ S, Module.finrank F W = k) ∧
    ∀ U : Submodule F (Fin n → F),
      Module.finrank F U = t →
        ∃! W : Submodule F (Fin n → F), W ∈ S ∧ U ≤ W

def HasNontrivialQSteiner (F : Type) [Field F] : Prop :=
  ∃ t k n : ℕ,
    2 ≤ t ∧ t < k ∧ k < n ∧
      ∃ S : Set (Submodule F (Fin n → F)),
        IsQSteinerSystem F n t k S

def claim_1 : Prop :=
  ∃ (q : ℕ) (F : Type) (hField : Field F) (hFinite : Fintype F),
    Fintype.card F = q ∧
      @HasNontrivialQSteiner F hField

end Audit.A2706s1
