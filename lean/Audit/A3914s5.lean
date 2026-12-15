import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s5

noncomputable def dimR (n : ℕ) (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  (Module.finrank (ZMod 2) X : ℝ)

noncomputable def indicatorVec (n : ℕ) (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  fun v => @ite ℝ (v ∈ X) (Classical.propDecidable (v ∈ X)) (1 : ℝ) (0 : ℝ)

noncomputable def uVec (n : ℕ) (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  fun v => (2 : ℝ) ^ (-(dimR n X / 2)) * indicatorVec n X v

noncomputable def innerR (n : ℕ) (f g : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ v : (Fin n → ZMod 2), f v * g v

noncomputable def distR (n : ℕ) (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  dimR n X + dimR n Y - 2 * dimR n (X ⊓ Y)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (C : Set (Submodule (ZMod 2) (Fin n → ZMod 2))),
      ∀ X ∈ C, ∀ Y ∈ C,
        (∀ v : Fin n → ZMod 2,
          uVec n X v =
            (2 : ℝ) ^ (-(dimR n X / 2)) * indicatorVec n X v) ∧
        innerR n (uVec n X) (uVec n Y) =
          (2 : ℝ) ^ (-((dimR n X + dimR n Y) / 2)) *
            (2 : ℝ) ^ (dimR n (X ⊓ Y)) ∧
        innerR n (uVec n X) (uVec n Y) =
          (2 : ℝ) ^ (-(distR n X Y / 2))

end Audit.A3914s5
