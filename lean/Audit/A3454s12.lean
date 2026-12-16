import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s12

noncomputable def hammingWeight {K : Type} [Field K] [Fintype K] {N : ℕ}
    (c : Fin N → K) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => c i ≠ 0).card

def euclideanDual {K : Type} [Field K] {N : ℕ}
    (C : Submodule K (Fin N → K)) : Submodule K (Fin N → K) :=
  Submodule.span K {b | ∀ c ∈ C, ∑ i, b i * c i = 0}

def isEuclideanLCD {K : Type} [Field K] {N : ℕ}
    (C : Submodule K (Fin N → K)) : Prop :=
  C ⊓ euclideanDual C = ⊥

def isMDS {K : Type} [Field K] [Fintype K] {N : ℕ}
    (C : Submodule K (Fin N → K)) (k : ℕ) : Prop :=
  Module.finrank K C = k ∧
    ∀ c ∈ C, c ≠ 0 → hammingWeight c = N + 1 - k

def claim_1 : Prop :=
  ∀ (p q m : ℕ) (K : Type) [Fintype K] [Field K],
    p.Prime →
    0 < m →
    q = p ^ m →
    Fintype.card K = q →
    ∀ k : ℕ,
      0 < k →
      (q - 1) % k = 0 →
      k < q - 1 →
      ∃ C : Submodule K (Fin (2 * k + 1) → K),
        isMDS C k ∧ isEuclideanLCD C

end Audit.A3454s12
