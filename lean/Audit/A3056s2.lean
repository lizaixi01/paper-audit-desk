import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3056s2

def IsReplete (A : Type) [Ring A]
    (C : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop) : Prop :=
  ∀ {M N : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N],
    Nonempty (M ≃ₗ[A] N) → C M → C N

def IsWide (A : Type) [Ring A]
    (W : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop) : Prop :=
  IsReplete A W ∧
  (∀ {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M],
    Subsingleton M → W M) ∧
  (∀ {M N : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N],
    W M → W N → W (M × N)) ∧
  (∀ {M N K : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    [AddCommGroup K] [Module A K] [Module.Finite A K]
    (f : M →ₗ[A] N),
    W M → W N → Nonempty (K ≃ₗ[A] LinearMap.ker f) → W K) ∧
  (∀ {M N : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (f : M →ₗ[A] N),
    W M → W N → W (N ⧸ LinearMap.range f)) ∧
  (∀ {X Y Z : Type} [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
    [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z),
    Function.Injective f → Function.Surjective g →
    LinearMap.range f = LinearMap.ker g → W X → W Z → W Y)

inductive GenSubcat (A : Type) [Ring A]
    (W : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop) :
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop
  | zero {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] :
      Subsingleton M → GenSubcat A W M
  | of {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] :
      W M → GenSubcat A W M
  | prod {M N : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
      [AddCommGroup N] [Module A N] [Module.Finite A N] :
      GenSubcat A W M → GenSubcat A W N → GenSubcat A W (M × N)
  | quot {M N : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
      [AddCommGroup N] [Module A N] [Module.Finite A N]
      (f : M →ₗ[A] N) :
      Function.Surjective f → GenSubcat A W M → GenSubcat A W N

inductive FiltSubcat (A : Type) [Ring A]
    (C : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop) :
    ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop
  | zero {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] :
      Subsingleton M → FiltSubcat A C M
  | of {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] :
      C M → FiltSubcat A C M
  | ext {X Y Z : Type} [AddCommGroup X] [Module A X] [Module.Finite A X]
      [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
      [AddCommGroup Z] [Module A Z] [Module.Finite A Z]
      (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) :
      Function.Injective f → Function.Surjective g →
      LinearMap.range f = LinearMap.ker g →
      FiltSubcat A C X → FiltSubcat A C Z → FiltSubcat A C Y

def claim_1 : Prop :=
  ∀ {K A : Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    (W : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M], Prop),
    IsWide A W →
    ∀ {M X : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
      [AddCommGroup X] [Module A X] [Module.Finite A X]
      (ι : X →ₗ[A] M),
      Function.Injective ι → W M → FiltSubcat A (GenSubcat A W) X → W X

end Audit.A3056s2
