import Mathlib

set_option autoImplicit false

namespace Audit.A1878s1

def restrictLin (X : Finset (Fin 2)) : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) where
  toFun u := fun i => u i.1
  map_add' u v := by
    funext i
    rfl
  map_smul' c u := by
    funext i
    rfl

def codeOf (G : Matrix (Fin 1) (Fin 2) (ZMod 2)) : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
  Submodule.span (ZMod 2) {fun j => G 0 j}

def puncturedCode (G : Matrix (Fin 1) (Fin 2) (ZMod 2)) (I : Finset (Fin 2)) :
    Submodule (ZMod 2) (I → ZMod 2) :=
  LinearMap.range ((restrictLin I).comp (codeOf G).subtype)

def supportedSub (G : Matrix (Fin 1) (Fin 2) (ZMod 2)) (X : Finset (Fin 2)) :
    Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
  codeOf G ⊓ ⨅ i : Fin 2, ⨅ _ : i ∉ X, LinearMap.ker (LinearMap.proj i)

def shortenedCode (G : Matrix (Fin 1) (Fin 2) (ZMod 2)) (X : Finset (Fin 2)) :
    Submodule (ZMod 2) (X → ZMod 2) :=
  LinearMap.range ((restrictLin X).comp (supportedSub G X).subtype)

noncomputable def rankOfSubmatrix (G : Matrix (Fin 1) (Fin 2) (ZMod 2)) (I : Finset (Fin 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (LinearMap.range (Matrix.mulVecLin (G.submatrix id fun i : I => i.1)))

def claim_1 : Prop :=
  ∀ G : Matrix (Fin 1) (Fin 2) (ZMod 2),
    Module.finrank (ZMod 2) (codeOf G) = 1 →
    (Module.finrank (ZMod 2) (shortenedCode G (Finset.univ \ ∅)) : ℤ)
      = 1 - (Module.finrank (ZMod 2) (puncturedCode G ∅) : ℤ) ∧
    1 - (Module.finrank (ZMod 2) (puncturedCode G ∅) : ℤ)
      = 1 - (rankOfSubmatrix G ∅ : ℤ)

end Audit.A1878s1
