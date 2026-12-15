import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s12

open Classical in
noncomputable def Ncount (K : Type*) [Field K] [Fintype K] (k : ℕ) (b : K) (D : Finset K) : ℕ :=
  ((Finset.powersetCard k D).filter (fun s => ∑ x ∈ s, x = b)).card

def claim_1 : Prop :=
  ∀ (p : ℕ) (K : Type*) [Field K] [Fintype K] [CharP K p] (D : Finset K) (k : ℕ) (b : K),
    p < Fintype.card K →
    1 ≤ k →
    k ≤ D.card →
    D.card ≤ Fintype.card K - 2 →
    |(Ncount K k b D : ℝ) - (1 / (Fintype.card K : ℝ)) * (D.card.choose k : ℝ)| ≤
      ((Fintype.card K - p : ℝ) / (Fintype.card K : ℝ)) *
        (Nat.choose (k + Fintype.card K - D.card - 2) (Fintype.card K - D.card - 2) : ℝ) *
        (Nat.choose (Fintype.card K / p - 1) (k / p) : ℝ)

end Audit.A3348s12
