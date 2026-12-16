import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3056s3

open CategoryTheory

def InMod (A : Type) [Ring A] (X : ModuleCat.{0} A) : Prop :=
  Module.Finite A X

def IsReplete (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  ∀ (X Y : ModuleCat.{0} A), C X → (↥X ≃ₗ[A] ↥Y) → C Y

def IsExtensionClosed (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  ∀ (Y : ModuleCat.{0} A) (S : Submodule A Y),
    C (ModuleCat.of A S) → C (ModuleCat.of A (Y ⧸ S)) → C Y

def IsQuotientClosed (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  ∀ (X Y : ModuleCat.{0} A) (f : X →ₗ[A] Y),
    C X → Function.Surjective f → C Y

def IsKernelClosed (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  ∀ (X Y : ModuleCat.{0} A) (f : X →ₗ[A] Y),
    C X → C Y → C (ModuleCat.of A (LinearMap.ker f))

def IsCokernelClosed (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  ∀ (X Y : ModuleCat.{0} A) (f : X →ₗ[A] Y),
    C X → C Y → C (ModuleCat.of A (Y ⧸ LinearMap.range f))

def IsWideSubcat (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  (∀ X : ModuleCat.{0} A, C X → InMod A X) ∧
  IsReplete A C ∧
  IsKernelClosed A C ∧
  IsCokernelClosed A C ∧
  IsExtensionClosed A C

def IsTorsionClass (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop) : Prop :=
  (∀ X : ModuleCat.{0} A, C X → InMod A X) ∧
  IsReplete A C ∧
  IsQuotientClosed A C ∧
  IsExtensionClosed A C

def GenPred (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop)
    (X : ModuleCat.{0} A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → ModuleCat.{0} A),
    (∀ i : ι, C (Y i)) ∧
    ∃ p : (∀ i : ι, Y i) →ₗ[A] X, Function.Surjective p

def FiltPred (A : Type) [Ring A] (C : ModuleCat.{0} A → Prop)
    (X : ModuleCat.{0} A) : Prop :=
  ∃ (n : ℕ) (F : ℕ → Submodule A X),
    F 0 = ⊥ ∧
    (∀ i : ℕ, i < n → F i ≤ F (i + 1)) ∧
    F n = ⊤ ∧
    ∀ i : ℕ, i < n →
      C (ModuleCat.of A
        (↥(F (i + 1)) ⧸ (F i).comap (F (i + 1)).subtype))

def TW (A : Type) [Ring A] (W : ModuleCat.{0} A → Prop) :
    ModuleCat.{0} A → Prop :=
  fun X => FiltPred A (GenPred A W) X

def AlphaPred (A : Type) [Ring A] (T : ModuleCat.{0} A → Prop)
    (X : ModuleCat.{0} A) : Prop :=
  T X ∧
  ∀ (Y : ModuleCat.{0} A), T Y →
    ∀ g : Y →ₗ[A] X, T (ModuleCat.of A (LinearMap.ker g))

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K]
    (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
    (∀ (W : ModuleCat.{0} A → Prop), IsWideSubcat A W →
      (∀ X : ModuleCat.{0} A, InMod A X →
        W X ↔ AlphaPred A (TW A W) X) ∧
      IsTorsionClass A (TW A W)) ∧
    ∀ (W₁ W₂ : ModuleCat.{0} A → Prop),
      IsWideSubcat A W₁ → IsWideSubcat A W₂ →
      TW A W₁ = TW A W₂ → W₁ = W₂

end Audit.A3056s3
