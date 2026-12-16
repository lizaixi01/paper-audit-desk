import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s3

def IsShortExact {A X Y Z : Type} [Ring A]
    [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) : Prop :=
  Function.Injective f ∧ LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g

def InAdd (A T N : Type) [Ring A]
    [AddCommGroup T] [Module A T]
    [AddCommGroup N] [Module A N] : Prop :=
  ∃ (ι : Type) (i : N →ₗ[A] (ι →₀ T)) (p : (ι →₀ T) →ₗ[A] N),
    p.comp i = LinearMap.id

def InGen (A T N : Type) [Ring A]
    [AddCommGroup T] [Module A T]
    [AddCommGroup N] [Module A N] : Prop :=
  ∃ (S : Type) (_ : AddCommGroup S) (_ : Module A S),
    InAdd A T S ∧ ∃ f : S →ₗ[A] N, Function.Surjective f

def InPres (A T N : Type) [Ring A]
    [AddCommGroup T] [Module A T]
    [AddCommGroup N] [Module A N] : Prop :=
  ∃ (T₁ : Type) (_ : AddCommGroup T₁) (_ : Module A T₁)
    (T₀ : Type) (_ : AddCommGroup T₀) (_ : Module A T₀),
    InAdd A T T₁ ∧ InAdd A T T₀ ∧
    ∃ (g : T₁ →ₗ[A] T₀) (f : T₀ →ₗ[A] N),
      LinearMap.range g = LinearMap.ker f ∧ Function.Surjective f

def InSubGen (A T N : Type) [Ring A]
    [AddCommGroup T] [Module A T]
    [AddCommGroup N] [Module A N] : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M),
    InGen A T M ∧ ∃ f : N →ₗ[A] M, Function.Injective f

def Ext1Zero (A M N : Type) [Ring A]
    [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module A E]
    (f : N →ₗ[A] E) (g : E →ₗ[A] M),
    IsShortExact f g → ∃ s : M →ₗ[A] E, g.comp s = LinearMap.id

def IsStarModule (A T : Type) [Ring A] [AddCommGroup T] [Module A T] : Prop :=
  (∀ (N : Type) [AddCommGroup N] [Module A N], InGen A T N ↔ InPres A T N) ∧
  (∀ (X Y Z : Type) [AddCommGroup X] [Module A X]
     [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
     (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z),
     InGen A T X → InGen A T Y → InGen A T Z →
     IsShortExact f g →
     ∀ h : T →ₗ[A] Z, ∃ k : T →ₗ[A] Y, g.comp k = h)

def IsTorsionClass (A : Type) [Ring A]
    (P : ∀ (M : Type) [AddCommGroup M] [Module A M], Prop) : Prop :=
  (∀ (X Y : Type) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
     (f : X →ₗ[A] Y), P X → Function.Surjective f → P Y) ∧
  (∀ (X Y Z : Type) [AddCommGroup X] [Module A X]
     [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
     (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z),
     P X → P Z → IsShortExact f g → P Y) ∧
  (∀ (ι : Type) (F : ι → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)],
     (∀ i, P (F i)) → P (Π₀ i, F i))

def IsExtProjectiveInGen (A T : Type) [Ring A] [AddCommGroup T] [Module A T] : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module A N], InGen A T N → Ext1Zero A T N

def claim_1 : Prop :=
  ∀ (A T : Type) [Ring A] [AddCommGroup T] [Module A T],
    let c1 : Prop := IsStarModule A T ∧ IsTorsionClass A (fun M _ _ => InGen A T M)
    let c2 : Prop :=
      (∀ (N : Type) [AddCommGroup N] [Module A N], InPres A T N ↔ InGen A T N) ∧
      IsExtProjectiveInGen A T
    let c3 : Prop :=
      ∀ (N : Type) [AddCommGroup N] [Module A N],
        InGen A T N ↔ (InSubGen A T N ∧ Ext1Zero A T N)
    (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c1 ↔ c3)

end Audit.A2919s3
