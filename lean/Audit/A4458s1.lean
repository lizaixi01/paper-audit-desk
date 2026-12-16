import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4458s1

open Finset

noncomputable def symAvg {n : ℕ} (y : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  (∑ s ∈ powersetCard k.val (univ : Finset (Fin n)), ∏ i ∈ s, y i) / n.choose k.val

def attainableTuple {n : ℕ} (s : Fin (n + 1) → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, ∀ k, s k = symAvg y k

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 1) → ℝ), attainableTuple s →
    ∀ t : ℝ, attainableTuple (fun k : Fin (n + 1) => t^k.val * s k)

end Audit.A4458s1
