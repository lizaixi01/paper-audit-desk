import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10775s1

def pyramidPartition {k t : ℕ} (r : ℕ) (S : Fin t → Finset (Fin k)) : Prop :=
  t = (k + r - 1) / r ∧
  (∀ a, (S a).Nonempty ∧ (S a).card ≤ r) ∧
  (∀ i : Fin k, ∃! a, i ∈ S a)

-- h is the number d - 2 of parity columns left intact.
def pyramidMotherWord {K : Type} [Field K] {k h : ℕ}
    (p₀ : Fin k → K) (p : Fin h → Fin k → K) (x : Fin k → K) :
    (Fin k ⊕ Option (Fin h)) → K
  | .inl i => x i
  | .inr none => ∑ a, p₀ a * x a
  | .inr (some j) => ∑ a, p j a * x a

def pyramidMotherMDS {K : Type} [Field K] {k h : ℕ}
    (p₀ : Fin k → K) (p : Fin h → Fin k → K) : Prop :=
  IsLeast {w : ℕ | ∃ x : Fin k → K, x ≠ 0 ∧
    w = {i | pyramidMotherWord p₀ p x i ≠ 0}.ncard} (h + 2)

def pyramidColumns {K : Type} [Field K] {k t h : ℕ}
    (S : Fin t → Finset (Fin k)) (p₀ : Fin k → K) (p : Fin h → Fin k → K) :
    (Fin k ⊕ Fin t ⊕ Fin h) → Fin k → K
  | .inl i => fun a => if a = i then 1 else 0
  | .inr (.inl b) => fun a => if a ∈ S b then p₀ a else 0
  | .inr (.inr j) => p j

-- [REPAIR] Exclude the erased position itself, as required by single-erasure
-- recovery and the text after the locality definition. Positions stay distinct.
def pyramidRepairCosts {K : Type} [Field K] {k : ℕ} {ι : Type}
    (C : ι → Fin k → K) (i : ι) : Set ℕ :=
  {m | ∃ (R : Finset ι) (a : ι → K), i ∉ R ∧ R.card = m ∧
    C i = ∑ j ∈ R, a j • C j}

-- [REPAIR] May have locality as large as k is read as a sharp upper
-- bound for each parameter triple. The attaining code and field can vary.
-- Require d ≥ 3 so at least one of the indicated parity positions exists.
def claim_1 : Prop :=
  ∀ k r d : ℕ, 0 < k → 0 < r → 3 ≤ d →
    (∀ (K : Type) [Field K] [Finite K] (t : ℕ) (S : Fin t → Finset (Fin k))
        (p₀ : Fin k → K) (p : Fin (d - 2) → Fin k → K),
      pyramidPartition r S → pyramidMotherMDS p₀ p →
      ∀ j : Fin (d - 2), ∃ m ≤ k,
        IsLeast (pyramidRepairCosts (pyramidColumns S p₀ p) (.inr (.inr j))) m) ∧
    (∃ (K : Type) (_ : Field K) (_ : Finite K) (t : ℕ) (S : Fin t → Finset (Fin k))
        (p₀ : Fin k → K) (p : Fin (d - 2) → Fin k → K),
      pyramidPartition r S ∧ pyramidMotherMDS p₀ p ∧
      ∀ j : Fin (d - 2),
        IsLeast (pyramidRepairCosts (pyramidColumns S p₀ p) (.inr (.inr j))) k)

end Audit.A10775s1
