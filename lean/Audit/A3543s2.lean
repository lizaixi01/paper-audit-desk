import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3543s2

structure RMod (A : Type) [Ring A] where
  carrier : Type
  instAddCommGroup : AddCommGroup carrier
  instModule : Module Aᵐᵒᵖ carrier

instance instAddCommGroupRMod {A : Type} [Ring A] (M : RMod A) :
    AddCommGroup M.carrier :=
  M.instAddCommGroup

instance instModuleRMod {A : Type} [Ring A] (M : RMod A) :
    Module Aᵐᵒᵖ M.carrier :=
  M.instModule

def IsTorsionPair {A : Type} [Ring A] (X Y : Set (RMod A)) : Prop :=
  (∀ X0 ∈ X, ∀ Y0 ∈ Y, ∀ f : X0.carrier →ₗ[Aᵐᵒᵖ] Y0.carrier, f = 0) ∧
  (∀ M : RMod A, ∃ X0 ∈ X, ∃ Y0 ∈ Y,
    ∃ f : X0.carrier →ₗ[Aᵐᵒᵖ] M.carrier,
    ∃ g : M.carrier →ₗ[Aᵐᵒᵖ] Y0.carrier,
      Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f = LinearMap.ker g)

def IsTTFTriple {A : Type} [Ring A] (X Y Z : Set (RMod A)) : Prop :=
  IsTorsionPair X Y ∧ IsTorsionPair Y Z

def IsIdempotentIdeal {A : Type} [Ring A] (I : Ideal A) : Prop :=
  I * I = I

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A],
    Nonempty
      ({ t : Set (RMod A) × Set (RMod A) × Set (RMod A) //
          IsTTFTriple t.1 t.2.1 t.2.2 } ≃
        { I : Ideal A // IsIdempotentIdeal I })

end Audit.A3543s2
