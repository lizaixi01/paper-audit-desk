import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s97

def subsetCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (b : K) (k : ℕ) : ℕ :=
  ((Finset.univ.powersetCard k).filter (fun t : Finset K => t.sum (fun a => a) = b)).card

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (b : K),
    ∀ k : ℕ, 1 ≤ k → k < Fintype.card K →
      subsetCount b k = subsetCount b (Fintype.card K + 1 - k)

end Audit.A4030s97
