import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s41

noncomputable def genBasisMatrix (F : Type) [Field F] (n : ℕ) (L : Submodule F (Fin n → F)) :
    Matrix (Module.Free.ChooseBasisIndex F L) (Fin n) F :=
  fun i j => ((Module.Free.chooseBasis F L) i : Fin n → F) j

noncomputable def perpSpace (F : Type) [Field F] (n : ℕ) (L : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  LinearMap.ker (Matrix.mulVecLin (genBasisMatrix F n L))

def isKCore (F : Type) [Field F] (n k : ℕ) (L : Submodule F (Fin n → F))
    (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ ({i : Fin n | v i ≠ 0} ⊆ (S : Set (Fin n)))

def isInfoCoords (F : Type) [Field F] (n : ℕ) (M : Submodule F (Fin n → F))
    (T : Finset (Fin n)) : Prop :=
  T.card = Module.finrank F M ∧
    ∀ f : (↑T : Type) → F, ∃ v ∈ M, ∀ i : (↑T : Type), v i = f i

def isGenMatrix (F : Type) [Field F] (n : ℕ) (M : Submodule F (Fin n → F))
    (m : ℕ) (G : Matrix (Fin m) (Fin n) F) : Prop :=
  LinearIndependent F G ∧ Submodule.span F (Set.range G) = M

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (L : Submodule F (Fin n → F))
    (S : Finset (Fin n)),
    (isKCore F n k L S ↔
        ∃ T : Finset (Fin n), S ⊆ T ∧ isInfoCoords F n (perpSpace F n L) T) ∧
      (isKCore F n k L S ↔
        ∀ (G : Matrix (Fin (n - Module.finrank F L)) (Fin n) F),
          isGenMatrix F n (perpSpace F n L) (n - Module.finrank F L) G →
            LinearIndependent F (fun j : (↑S : Type) => fun i : Fin (n - Module.finrank F L) =>
              G i j))

end Audit.A3748s41
