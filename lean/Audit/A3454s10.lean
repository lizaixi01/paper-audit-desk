import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s10

noncomputable def hammingWeight {n : ℕ} {F : Type*} [Zero F] (v : Fin n → F) : ℕ :=
  Set.ncard {i : Fin n | v i ≠ 0}

def euclideanDual {n : ℕ} {F : Type*} [CommSemiring F]
    (C : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  {b | ∀ c ∈ C, ∑ i : Fin n, b i * c i = 0}

def isEuclideanLCD {n : ℕ} {F : Type*} [CommSemiring F]
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x : Fin n → F, x ∈ C → x ∈ euclideanDual C → x = 0

noncomputable def codeMinDistance {n : ℕ} {F : Type*} [CommSemiring F]
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {d : ℕ | ∃ c : Fin n → F, c ∈ C ∧ c ≠ 0 ∧ hammingWeight c = d}

def isMDSCode {n : ℕ} {F : Type*} [Field F]
    (C : Submodule F (Fin n → F)) : Prop :=
  codeMinDistance C = n + 1 - Module.finrank F C

def claim_1 : Prop :=
  ∀ m : ℕ, 1 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      (∃ C : Submodule F (Fin (2 ^ m + 2) → F),
        Module.finrank F C = 3 ∧
        codeMinDistance C = 2 ^ m ∧
        isMDSCode C ∧
        isEuclideanLCD C) ∧
      (∃ C : Submodule F (Fin (2 ^ m + 2) → F),
        Module.finrank F C = 2 ^ m - 1 ∧
        codeMinDistance C = 4 ∧
        isMDSCode C ∧
        isEuclideanLCD C)

end Audit.A3454s10
