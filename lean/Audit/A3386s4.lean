import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s4

universe u v w

def InjectiveModule (A : Type u) (E : Type v) [Ring A] [AddCommGroup E]
    [Module Aᵐᵒᵖ E] : Prop :=
  ∀ (X : Type (max u v)) [AddCommGroup X] [Module Aᵐᵒᵖ X]
    (S : Submodule Aᵐᵒᵖ X) (f : S →ₗ[Aᵐᵒᵖ] E),
      ∃ g : X →ₗ[Aᵐᵒᵖ] E, ∀ x : S, g ↑x = f x

def IsEssentialSubmodule (A : Type u) (E : Type v) [Ring A] [AddCommGroup E]
    [Module Aᵐᵒᵖ E] (S : Submodule Aᵐᵒᵖ E) : Prop :=
  ∀ T : Submodule Aᵐᵒᵖ E, T ≠ ⊥ → S ⊓ T ≠ ⊥

def AutomorphismInvariant (A : Type u) (M : Type v) [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] : Prop :=
  ∀ (E : Type (max u v)) [AddCommGroup E] [Module Aᵐᵒᵖ E]
    (j : M →ₗ[Aᵐᵒᵖ] E),
      Function.Injective j → InjectiveModule A E →
        IsEssentialSubmodule A E (LinearMap.range j) →
          ∀ σ : E ≃ₗ[Aᵐᵒᵖ] E, ∀ x : M, ∃ y : M, σ (j x) = j y

def IndecomposableModule (A : Type u) (N : Type v) [Ring A] [AddCommGroup N]
    [Module Aᵐᵒᵖ N] : Prop :=
  ∀ P Q : Submodule Aᵐᵒᵖ N, IsCompl P Q → P = ⊥ ∨ P = ⊤

def IsInternalDirectSum (A : Type u) (M : Type v) [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] {ι : Type w} (D : ι → Submodule Aᵐᵒᵖ M) : Prop :=
  (⨆ i : ι, D i) = ⊤ ∧
    ∀ i : ι, Disjoint (D i) (⨆ j : ι, ⨆ (_ : j ≠ i), D j)

def SelectedSum (A : Type u) (M : Type v) [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] {ι : Type w} (D : ι → Submodule Aᵐᵒᵖ M)
    (I' : Set ι) : Submodule Aᵐᵒᵖ M :=
  ⨆ i : ι, ⨆ (_ : i ∈ I'), D i

def IsDirectSummand (A : Type u) (M : Type v) [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] (N : Submodule Aᵐᵒᵖ M) : Prop :=
  ∃ Q : Submodule Aᵐᵒᵖ M, IsCompl N Q

def ComplementsDirectSummands (A : Type u) (M : Type v) [Ring A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] {ι : Type w}
    (D : ι → Submodule Aᵐᵒᵖ M) : Prop :=
  ∀ N : Submodule Aᵐᵒᵖ M, IsDirectSummand A M N →
    ∃ I' : Set ι, IsCompl N (SelectedSum A M D I')

def claim_1 : Prop :=
  ∀ (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module Aᵐᵒᵖ M],
    AutomorphismInvariant A M →
      ∀ (ι : Type w) (D : ι → Submodule Aᵐᵒᵖ M),
        (∀ i : ι, IndecomposableModule A (D i)) →
          IsInternalDirectSum A M D →
            ComplementsDirectSummands A M D

end Audit.A3386s4
