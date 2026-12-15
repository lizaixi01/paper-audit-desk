import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s41

def VectorSupport {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def OrthogonalComplement {F : Type*} [Field F] {n : Nat}
    (L : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  {v | ∀ x ∈ L, dotProduct v x = 0}

def GeneratorColumnsIndependent {F : Type*} [Field F] {n : Nat}
    (M : Set (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  ∀ a : S → F,
    (∀ v ∈ M, ∑ i : S, a i * v i.1 = 0) →
    ∀ i : S, a i = 0

def InformationCoordinates {F : Type*} [Field F] {n : Nat}
    (M : Set (Fin n → F)) (T : Finset (Fin n)) : Prop :=
  T.card = (Finset.univ : Finset (Fin n)).card ∧
    GeneratorColumnsIndependent M T

def KCore {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (L : Submodule F (Fin n → F)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ (VectorSupport v ⊆ S)

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (q n k : Nat),
    (∃ p : Nat, Nat.Prime p ∧ ∃ e : Nat, 0 < e ∧ q = p ^ e) →
    Fintype.card F = q →
    ∀ (L : Submodule F (Fin n → F)) (S : Finset (Fin n)),
      S.card = k →
      (KCore L S ↔
        (∃ T : Finset (Fin n),
          S ⊆ T ∧ InformationCoordinates (OrthogonalComplement L) T)) ↔
        GeneratorColumnsIndependent (OrthogonalComplement L) S

end Audit.A3680s41
