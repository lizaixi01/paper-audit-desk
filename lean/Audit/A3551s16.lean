import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s16

def stackRows {F : Type} {a b q : ℕ}
    (A : Matrix (Fin a) (Fin q) F)
    (B : Matrix (Fin b) (Fin q) F) :
    Matrix (Sum (Fin a) (Fin b)) (Fin q) F :=
  fun i j =>
    match i with
    | Sum.inl i' => A i' j
    | Sum.inr i' => B i' j

def IsAffineLinearSpaceOfDim {F : Type} [Field F] {n : ℕ}
    (s : Set (Fin n → F)) (d : ℕ) : Prop :=
  ∃ x0 : Fin n → F, x0 ∈ s ∧
    ∃ V : Submodule F (Fin n → F),
      Module.finrank F V = d ∧
        ∀ x : Fin n → F, x ∈ s ↔ x - x0 ∈ V

def claim_1 : Prop :=
  ∀ (a b q : ℕ) (F : Type) [Field F]
    (A : Matrix (Fin a) (Fin q) F)
    (B : Matrix (Fin b) (Fin q) F)
    (c : Fin b → F),
    (∃ w : Fin q → F, Matrix.mulVec B w = c) →
      IsAffineLinearSpaceOfDim
        {x : Fin a → F |
          ∃ w : Fin q → F,
            Matrix.mulVec A w = x ∧ Matrix.mulVec B w = c}
        (Matrix.rank (stackRows A B) - Matrix.rank B)

end Audit.A3551s16
