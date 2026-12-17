import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s96

def subsetCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (b : K) (k : ℕ) : ℕ :=
  ((Finset.univ.powersetCard k).filter (fun t : Finset K => t.sum (fun a => a) = b)).card

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : K),
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card K ∧
      (∀ j : ℕ, 1 ≤ j → j < m → subsetCount b j ≤ subsetCount b (j+1)) ∧
      (∀ j : ℕ, m ≤ j → j < Fintype.card K → subsetCount b (j+1) ≤ subsetCount b j)

end Audit.A4030s96
