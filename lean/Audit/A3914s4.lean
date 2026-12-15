import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s4

noncomputable def indVec (n : ℕ) (X : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → ℝ :=
  Set.indicator (X : Set (Fin n → ZMod 2)) (fun _ => 1)

def interSub (n : ℕ) (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) := X ⊓ Y

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)),
    (∑ v : Fin n → ZMod 2, indVec n X v * indVec n Y v)
      = (((interSub n X Y) : Set (Fin n → ZMod 2)).ncard : ℝ) ∧
    ((interSub n X Y) : Set (Fin n → ZMod 2)).ncard
      = 2 ^ Module.finrank (ZMod 2) (interSub n X Y)

end Audit.A3914s4
