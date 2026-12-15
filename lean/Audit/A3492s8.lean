import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s8

-- A loss metric: takes a sequence of true arrival times (increasing naturals)
-- and a sequence of predictions (non-increasing reals) and returns a real loss.
def lossFun : Type := List ℕ → List ℝ → ℝ

-- Spread of a loss function, as in Definition 2.3 of the paper:
-- S_ℓ(m) = min { T : ∀ A_T ∈ 𝒜_T, B_T ∈ 𝓑_T : ℓ(A_T, B_T) ≥ m }
-- where 𝒜_T is the set of strictly increasing integer sequences of length T
-- and 𝓑_T is the set of non-increasing real sequences of length T.
noncomputable def spread (ℓ : lossFun) (m : ℝ) : ℕ :=
  sInf {T : ℕ |
    ∀ (A : List ℕ) (B : List ℝ),
      A.length = T →
      B.length = T →
      List.Pairwise (· < ·) A →
      List.Pairwise (fun x y => x ≥ y) B →
      m ≤ ℓ A B}

-- η : phase index → chain index → cumulative prediction error on the chain
-- E : phase index → chain index → expected length of the chain
def claim_1 : Prop :=
  ∀ (ℓ : lossFun) (η : ℕ → ℕ → ℝ) (E : ℕ → ℕ → ℝ) (r c : ℕ),
    E r c ≤ 1 + (spread ℓ (η r c) : ℝ)

end Audit.A3492s8
