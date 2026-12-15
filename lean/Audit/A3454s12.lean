import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s12

noncomputable def hammingWeight {K : Type} [Zero K] {n : ℕ} (v : Fin n → K) : ℕ :=
  Set.ncard {i : Fin n | v i ≠ 0}

noncomputable def minDistance {K : Type} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = d}

def IsEuclideanLCD {K : Type} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i, x i * y i = 0) → x = 0

def IsMDS {K : Type} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  minDistance C = n + 1 - Module.finrank K C

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (k : ℕ),
    0 < k → k ∣ (Fintype.card K - 1) → k < Fintype.card K - 1 →
    ∃ C : Submodule K (Fin (2 * k + 1) → K),
      Module.finrank K C = k ∧ IsEuclideanLCD C ∧ IsMDS C

end Audit.A3454s12
