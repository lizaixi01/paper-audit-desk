import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s6

def claimAutomorphismInvariant
    (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module (MulOpposite A) M] : Prop :=
  ∀ (N : Submodule (MulOpposite A) M) (f : N →ₗ[MulOpposite A] M),
    Function.Injective f →
      ∃ g : M →ₗ[MulOpposite A] M, ∀ x : N, g (x : M) = f x

def claimDirectlyFiniteEnd
    (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module (MulOpposite A) M] : Prop :=
  ∀ f g : Module.End (MulOpposite A) M, f * g = 1 → g * f = 1

def claimJacobson
    (E : Type*) [Ring E] (x : E) : Prop :=
  ∀ y : E, IsUnit (1 - x * y)

def claimUnitRegularModuloJacobson
    (E : Type*) [Ring E] : Prop :=
  ∀ x : E, ∃ u : E,
    (∃ v : E, claimJacobson E (1 - u * v) ∧ claimJacobson E (1 - v * u)) ∧
      claimJacobson E (x - x * u * x)

def claim_1 : Prop :=
  ∀ (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module (MulOpposite A) M],
    claimAutomorphismInvariant A M →
      claimDirectlyFiniteEnd A M →
        claimUnitRegularModuloJacobson (Module.End (MulOpposite A) M)

end Audit.A3386s6
