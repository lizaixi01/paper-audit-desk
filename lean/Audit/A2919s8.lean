import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s8

open scoped BigOperators Classical

abbrev RightModule (A : Type) [Ring A] := ModuleCat.{0} (MulOpposite A)

def additiveClosure {A : Type} [Ring A] (T X : RightModule A) : Prop :=
  ∃ (ι : Type) (inclusion : X →ₗ[MulOpposite A] (ι →₀ T))
    (projection : (ι →₀ T) →ₗ[MulOpposite A] X),
    projection.comp inclusion = LinearMap.id

def generatedBy {A : Type} [Ring A] (T X : RightModule A) : Prop :=
  ∃ (ι : Type) (f : (ι →₀ T) →ₗ[MulOpposite A] X), Function.Surjective f

def presentedBy {A : Type} [Ring A] (T X : RightModule A) : Prop :=
  ∃ (U V : RightModule A) (f : U →ₗ[MulOpposite A] V) (g : V →ₗ[MulOpposite A] X),
    additiveClosure T U ∧ additiveClosure T V ∧ Function.Exact f g ∧ Function.Surjective g

def extProjective {A : Type} [Ring A] (C : RightModule A → Prop) (P : RightModule A) : Prop :=
  ∀ (X Y : RightModule A) (f : X →ₗ[MulOpposite A] Y) (g : Y →ₗ[MulOpposite A] P),
    C X → Function.Injective f → Function.Exact f g → Function.Surjective g →
    ∃ sectionMap : P →ₗ[MulOpposite A] Y, g.comp sectionMap = LinearMap.id

def finiteOverEndomorphisms {A : Type} [Ring A] (T : RightModule A) : Prop :=
  ∃ (n : ℕ) (generators : Fin n → T),
    ∀ x : T, ∃ endomorphisms : Fin n → (T →ₗ[MulOpposite A] T),
      (∑ i : Fin n, endomorphisms i (generators i)) = x

def finendoQuasitilting {A : Type} [Ring A] (T : RightModule A) : Prop :=
  finiteOverEndomorphisms T ∧ (∀ X, presentedBy T X ↔ generatedBy T X) ∧
    extProjective (generatedBy T) T

set_option maxHeartbeats 100000 in
def torsionClass {A : Type} [Ring A] (C : RightModule A → Prop) : Prop :=
  (∀ (X Y : RightModule A) (f : X →ₗ[MulOpposite A] Y),
    C X → Function.Surjective f → C Y) ∧
  (∀ (X Y Z : RightModule A) (f : X →ₗ[MulOpposite A] Y) (g : Y →ₗ[MulOpposite A] Z),
    C X → C Z → Function.Injective f → Function.Exact f g → Function.Surjective g → C Y) ∧
  (∀ (ι : Type) (parts : ι → RightModule A), (∀ i, C (parts i)) →
    C (ModuleCat.of (MulOpposite A) (DirectSum ι (fun i => (parts i : Type)))))

set_option maxHeartbeats 100000 in
def approximatingTorsionClass {A : Type} [Ring A] (C : RightModule A → Prop) : Prop :=
  torsionClass C ∧
  ∀ X : RightModule A,
    ∃ (Y Z : RightModule A) (f : X →ₗ[MulOpposite A] Y) (g : Y →ₗ[MulOpposite A] Z),
      C Y ∧ C Z ∧ Function.Exact f g ∧ Function.Surjective g ∧
      (∀ W : RightModule A, C W → ∀ h : X →ₗ[MulOpposite A] W,
        ∃ k : Y →ₗ[MulOpposite A] W, k.comp f = h) ∧ extProjective C Z

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (A : Type) [Ring A],
    (∀ T : RightModule A, finendoQuasitilting T → approximatingTorsionClass (generatedBy T)) ∧
    (∀ T U : RightModule A, finendoQuasitilting T → finendoQuasitilting U →
      ((∀ X, additiveClosure T X ↔ additiveClosure U X) ↔
        (∀ X, generatedBy T X ↔ generatedBy U X))) ∧
    (∀ C : RightModule A → Prop, approximatingTorsionClass C →
      ∃ T : RightModule A, finendoQuasitilting T ∧ ∀ X, C X ↔ generatedBy T X)

end Audit.A2919s8
