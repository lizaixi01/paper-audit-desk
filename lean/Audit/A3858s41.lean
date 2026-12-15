import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s41

noncomputable def vecSupp (F : Type) [Field F] (n : ℕ) (v : Fin n → F) : Set (Fin n) :=
  {i | v i ≠ 0}

noncomputable def dotLin (F : Type) [Field F] (n : ℕ) (v : Fin n → F) :
    (Fin n → F) →ₗ[F] F :=
  ∑ i : Fin n, v i • LinearMap.proj i

noncomputable def codePerp (F : Type) [Field F] (n : ℕ) (L : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  ⨅ (v : ↥L), LinearMap.ker (dotLin F n ((v : Fin n → F)))

def IsInformationCoords (F : Type) [Field F] (n : ℕ) (M : Submodule F (Fin n → F))
    (T : Finset (Fin n)) : Prop :=
  (T.card : ℕ) = Module.finrank F M ∧ ∀ v ∈ M, (∀ i ∈ T, v i = 0) → v = 0

def IsGeneratorMatrix (F : Type) [Field F] (m n : ℕ) (M : Submodule F (Fin n → F))
    (G : Matrix (Fin m) (Fin n) F) : Prop :=
  LinearIndependent F (fun i : Fin m => G i) ∧
  Submodule.span F (Set.range (fun i : Fin m => G i)) = M

def isKCore (F : Type) [Field F] (n : ℕ) (L : Submodule F (Fin n → F))
    (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ (vecSupp F n v ⊆ (S : Set (Fin n)))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (L : Submodule F (Fin n → F))
    (S : Finset (Fin n)), S.card = k →
    (isKCore F n L S ↔
      ∃ T : Finset (Fin n), IsInformationCoords F n (codePerp F n L) T ∧ S ⊆ T) ∧
    (isKCore F n L S ↔
      ∀ G : Matrix (Fin (n - Module.finrank F L)) (Fin n) F,
        IsGeneratorMatrix F (n - Module.finrank F L) n (codePerp F n L) G →
        LinearIndependent F (fun j : ↥S => fun i : Fin (n - Module.finrank F L) =>
          G i (j : Fin n)))

end Audit.A3858s41
