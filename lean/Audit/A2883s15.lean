import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s15

def booleanMatrix (n : ℕ) := Matrix (Fin n) (Fin n) Bool

def supportsBooleanMatrix {n : ℕ} (M : booleanMatrix n)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, match M i j with
    | true => A i j ≠ 0
    | false => A i j = 0

def nondeterministicRankSet {n : ℕ} (M : booleanMatrix n) : Set ℕ :=
  {k | ∃ A : Matrix (Fin n) (Fin n) ℝ, supportsBooleanMatrix M A ∧ A.rank = k}

noncomputable def nondeterministicRank {n : ℕ} (M : booleanMatrix n) : ℕ :=
  sInf (nondeterministicRankSet M)

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ M : booleanMatrix n,
    nondeterministicRank M = sInf (nondeterministicRankSet M)

end Audit.A2883s15
