import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s18

def SubmoduleFamilyInternalDirectSum {R M I : Type}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (A : I → Submodule Rᵐᵒᵖ M) : Prop :=
  iSupIndep A ∧ ⨆ i, A i = ⊤

def RightModuleHasExchangeProperty (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module Rᵐᵒᵖ A]
    (M' N : Submodule Rᵐᵒᵖ A),
    IsCompl M' N →
    Nonempty (M' ≃ₗ[Rᵐᵒᵖ] M) →
    ∀ (I : Type) (A_i : I → Submodule Rᵐᵒᵖ A),
      SubmoduleFamilyInternalDirectSum A_i →
      ∃ B : I → Submodule Rᵐᵒᵖ A,
        (∀ i, B i ≤ A_i i) ∧
        iSupIndep B ∧
        IsCompl M' (⨆ i, B i)

def RightModuleHasFiniteExchangeProperty (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module Rᵐᵒᵖ A]
    (M' N : Submodule Rᵐᵒᵖ A),
    IsCompl M' N →
    Nonempty (M' ≃ₗ[Rᵐᵒᵖ] M) →
    ∀ (I : Type) (hI : Finite I) (A_i : I → Submodule Rᵐᵒᵖ A),
      SubmoduleFamilyInternalDirectSum A_i →
      ∃ B : I → Submodule Rᵐᵒᵖ A,
        (∀ i, B i ≤ A_i i) ∧
        iSupIndep B ∧
        IsCompl M' (⨆ i, B i)

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M],
    RightModuleHasExchangeProperty R M →
    RightModuleHasFiniteExchangeProperty R M

end Audit.A3386s18
