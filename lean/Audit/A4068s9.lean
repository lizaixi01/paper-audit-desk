import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4068s9

def kSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard k

def isIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def degree (F : Finset (Finset ℕ)) (i : ℕ) : ℕ :=
  (F.filter (fun A => i ∈ A)).card

def maxDegree (n : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  (Finset.Icc 1 n).sup (degree F)

def diversity (n : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  F.card - maxDegree n F

noncomputable def realChoose (x : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Finset.range m, (x - (i : ℝ))) / (Nat.factorial m : ℝ)

def claim_1 : Prop :=
  ∀ (n k : ℕ), 0 < k → 2 * k < n →
    ∀ (F : Finset (Finset ℕ)),
      F ⊆ kSubsets n k →
      isIntersecting F →
      ∀ (u : ℝ), 3 ≤ u → u ≤ (k : ℝ) →
        realChoose ((n : ℝ) - u - 1) (n - k - 1) ≤ (diversity n F : ℝ) →
        (F.card : ℝ) ≤
          (Nat.choose (n - 1) (k - 1) : ℝ) +
          realChoose ((n : ℝ) - u - 1) (n - k - 1) -
          realChoose ((n : ℝ) - u - 1) (k - 1)

end Audit.A4068s9
