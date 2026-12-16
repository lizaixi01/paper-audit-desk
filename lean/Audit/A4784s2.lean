import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s2

/-- Each colour class is a symmetric loop-free relation. The uncoloured graph
is their disjoint union. The vertex count m is cn. -/
def hasPath {m : ℕ} (n : ℕ) (E : Fin m → Fin m → Prop) : Prop :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧
    ∀ i j : Fin n, i.val + 1 = j.val → E (f i) (f j)

def gap {m : ℕ} (n : ℕ) (E : Fin m → Fin m → Prop) : Prop :=
  ∃ U W : Finset (Fin m), Disjoint U W ∧
    U.card = (m - n) / 2 ∧ W.card = (m - n) / 2 ∧
    ∀ i ∈ U, ∀ j ∈ W, ¬ E i j

/-- Lemma 2.1. Take the floor when the stated common size is not integral. -/
def claim_1 : Prop :=
  ∀ n m : ℕ, 0 < n → n < m →
  ∀ B R : Fin m → Fin m → Prop,
  (∀ i j, B i j → B j i) → (∀ i j, R i j → R j i) →
  (∀ i, ¬ B i i) → (∀ i, ¬ R i i) → (∀ i j, B i j → ¬ R i j) →
  ¬ hasPath n B → ¬ hasPath n R → gap n B ∧ gap n R

end Audit.A4784s2
