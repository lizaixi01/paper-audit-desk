import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s41

def Supp {F : Type} [Field F] {n : ℕ} [DecidableEq F] (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def dualOf {F : Type} [Field F] {n : ℕ} (L : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  Submodule.span F {w : Fin n → F | ∀ v ∈ L, ∑ i, w i * v i = 0}

def IsKCore {F : Type} [Field F] {n : ℕ} [DecidableEq F]
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ (Supp v ⊆ S)

def IsInfoSet {F : Type} [Field F] {n : ℕ}
    (K : Submodule F (Fin n → F)) (I : Finset (Fin n)) : Prop :=
  I.card = Module.finrank F K ∧ ∀ v ∈ K, (∀ i ∈ I, v i = 0) → v = 0

def GenMatColumnsIndep {F : Type} [Field F] {n : ℕ}
    (K : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  LinearIndependent F
    (fun (j : S) =>
      (fun (t : Fin (Module.finrank F K)) => (Module.finBasis F K t : Fin n → F) j))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    ∀ (n k : ℕ) (L : Submodule F (Fin n → F)) (S : Finset (Fin n)),
      S.card = k →
      (IsKCore L S ↔ ∃ I : Finset (Fin n), IsInfoSet (dualOf L) I ∧ S ⊆ I) ∧
      (IsKCore L S ↔ GenMatColumnsIndep (dualOf L) S)

end Audit.A3713s41
