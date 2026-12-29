import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10731s4

open Finset
abbrev Stream {K : ℕ} (d : Fin K → ℕ) := Σ i : Fin K, Fin (d i)

def proper {K : ℕ} (M N d : Fin K → ℕ) : Prop :=
  ∀ S : Finset (Stream d × Stream d), (∀ e ∈ S, e.1.1 ≠ e.2.1) →
    S.card ≤ (∑ b ∈ S.image Prod.fst, (N b.1 - d b.1)) +
      (∑ b ∈ S.image Prod.snd, (M b.1 - d b.1))

def claim_1 : Prop :=
  ∀ (K : ℕ) (M N d : Fin K → ℕ), 0 < K →
    (∀ i, d i ≤ min (M i) (N i)) →
    (∑ i, d i * (M i + N i - 2 * d i)) <
      (∑ i, ∑ j ∈ univ.erase i, d i * d j) →
    ¬ proper M N d

end Audit.A10731s4
