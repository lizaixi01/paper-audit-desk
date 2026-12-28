import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s59

def vectorWeight (n : ℕ) (b : Fin n → ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)), b i

def isBinaryVector (n : ℕ) (b : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, b i = 0 ∨ b i = 1

def isZeroVector (n : ℕ) (b : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, b i = 0

def basisVector (n : ℕ) (i : Fin n) : Fin n → ℕ :=
  fun j => if j = i then 1 else 0

def cartesianBasis (n : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.image (basisVector n)

def isCvetBasis (n : ℕ) (B : Finset (Fin n → ℕ)) : Prop :=
  (∀ b ∈ B, isBinaryVector n b ∧ ¬ isZeroVector n b) ∧
    (∀ i : Fin n, ∃ b ∈ B, b i = 1)

def claim_1 : Prop :=
  ∀ (n : ℕ) (B : Finset (Fin n → ℕ)),
    isCvetBasis n B →
      (¬ ∃ b, b ∈ B ∧ vectorWeight n b > 1) →
        B = cartesianBasis n

end Audit.A3636s59
