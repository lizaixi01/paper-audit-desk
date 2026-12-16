import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s1

open CategoryTheory

def inAdd (A : Type) [Ring A] (T X : ModuleCat.{0, 0} Aᵐᵒᵖ) : Prop :=
  ∃ (I : Type) (f : X ⟶ ModuleCat.of Aᵐᵒᵖ (DirectSum I (fun _ : I => T)))
    (g : ModuleCat.of Aᵐᵒᵖ (DirectSum I (fun _ : I => T)) ⟶ X), f ≫ g = 𝟙 X

def inGen (A : Type) [Ring A] (T X : ModuleCat.{0, 0} Aᵐᵒᵖ) : Prop :=
  ∃ (Y : ModuleCat.{0, 0} Aᵐᵒᵖ) (p : Y ⟶ X), inAdd A T Y ∧ Epi p

def inPerp1 (A : Type) [Ring A] (T N : ModuleCat.{0, 0} Aᵐᵒᵖ) : Prop :=
  Subsingleton (Abelian.Ext T N 1)

def inCirc (A : Type) [Ring A] (T N : ModuleCat.{0, 0} Aᵐᵒᵖ) : Prop :=
  ∀ f : T ⟶ N, f = 0

def isTorsionPair (A : Type) [Ring A] (Tcal Fcal : ModuleCat.{0, 0} Aᵐᵒᵖ → Prop) : Prop :=
  (∀ X Y : ModuleCat.{0, 0} Aᵐᵒᵖ, Tcal X → Fcal Y → ∀ f : X ⟶ Y, f = 0) ∧
  (∀ X : ModuleCat.{0, 0} Aᵐᵒᵖ, (∀ Y : ModuleCat.{0, 0} Aᵐᵒᵖ, Fcal Y → ∀ f : X ⟶ Y, f = 0) → Tcal X) ∧
  (∀ Y : ModuleCat.{0, 0} Aᵐᵒᵖ, (∀ X : ModuleCat.{0, 0} Aᵐᵒᵖ, Tcal X → ∀ f : X ⟶ Y, f = 0) → Fcal Y) ∧
  (∀ M : ModuleCat.{0, 0} Aᵐᵒᵖ, ∃ (X Y : ModuleCat.{0, 0} Aᵐᵒᵖ) (f : X ⟶ M) (g : M ⟶ Y)
    (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact ∧ Tcal X ∧ Fcal Y)

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (T : ModuleCat.{0, 0} Aᵐᵒᵖ),
    (∀ X : ModuleCat.{0, 0} Aᵐᵒᵖ, inGen A T X → inPerp1 A T X) →
    isTorsionPair A (inGen A T) (inCirc A T)

end Audit.A2919s1
