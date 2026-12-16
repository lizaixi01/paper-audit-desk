import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s10

def rowSpaceF (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) : Submodule F (Fin n → E) :=
  Submodule.span F (Set.range fun i : Fin m => fun j : Fin n => A i j)

def colSpanF (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) (j : Fin n) : Submodule F E :=
  Submodule.span F (Set.range fun i : Fin m => A i j)

noncomputable def colDimF (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) (j : Fin n) : ℕ :=
  Module.finrank F ↥(colSpanF F A j)

def rowSpaceRestrictF (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) E) (J : Finset (Fin n)) :
    Submodule F (↥J → E) :=
  Submodule.span F (Set.range fun i : Fin m => fun j : ↥J => A i j.val)

noncomputable def claim_1 : Prop :=
  ∀ (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E]
    (l m n : ℕ),
    Module.finrank F E = l →
    ∀ A : Matrix (Fin m) (Fin n) E,
      (Module.finrank F ↥(rowSpaceF F A) ≤ ∑ j : Fin n, colDimF F A j) ∧
      ((Module.finrank F ↥(rowSpaceF F A) = ∑ j : Fin n, colDimF F A j) →
        ∀ J : Finset (Fin n),
          Module.finrank F ↥(rowSpaceRestrictF F A J) =
            ∑ j ∈ J, colDimF F A j)

end Audit.A3416s10
