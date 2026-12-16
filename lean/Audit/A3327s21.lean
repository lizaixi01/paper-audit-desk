import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3327s21

abbrev V3 : Type := Fin 3 → ZMod 2

abbrev V3star : Type := V3 →ₗ[ZMod 2] ZMod 2

noncomputable def Hker (f : V3star) : Submodule (ZMod 2) V3 := LinearMap.ker f

noncomputable def C0set : Set (Submodule (ZMod 2) V3) :=
  {⊥} ∪ {S | ∃ f : V3star, f ≠ 0 ∧ Hker f = S}

open Classical in
noncomputable def Cf (f : V3star) : Submodule (ZMod 2) V3 :=
  if f = 0 then ⊥ else Hker f

noncomputable def boxsum (X Y : Submodule (ZMod 2) V3) : Submodule (ZMod 2) V3 :=
  Cf (Function.invFun Cf X + Function.invFun Cf Y)

def claim_1 : Prop :=
  Set.BijOn Cf Set.univ C0set ∧
  (∀ f g : V3star, Cf (f + g) = boxsum (Cf f) (Cf g)) ∧
  (∀ X ∈ C0set, ∀ Y ∈ C0set, boxsum X Y ∈ C0set) ∧
  (∀ X ∈ C0set, ∀ Y ∈ C0set, boxsum X Y = boxsum Y X) ∧
  (∀ X ∈ C0set, ∀ Y ∈ C0set, ∀ Z ∈ C0set,
    boxsum (boxsum X Y) Z = boxsum X (boxsum Y Z)) ∧
  (⊥ ∈ C0set) ∧
  (∀ X ∈ C0set, boxsum ⊥ X = X) ∧
  (∀ X ∈ C0set, boxsum X X = ⊥) ∧
  (∀ X ∈ C0set, X ≠ ⊥ → boxsum X X = ⊥ ∧ X ≠ ⊥) ∧
  Set.ncard C0set = 8

end Audit.A3327s21
