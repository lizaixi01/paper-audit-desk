import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s4

open scoped Classical

/-- The family `P_i^(l) = {P ∈ ([n] choose l) : [i] ⊆ P}` on `Fin n`, where `[i] = {x : x.val < i}`. -/
noncomputable def familyP (n l i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard l (Finset.univ : Finset (Fin n))).filter
    (fun P => ∀ x : Fin n, x.val < i → x ∈ P)

/-- The family `R_i^(k) = {R ∈ ([n] choose k) : R ∩ [i] ≠ ∅}` on `Fin n`. -/
noncomputable def familyR (n k i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
    (fun R => ∃ x ∈ R, x.val < i)

/-- Lexicographic order `A ≺_L B` on subsets of `Fin n`: `min (A \ B) < min (B \ A)`. -/
def lexLt {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ ∃ a ∈ A \ B, ∀ b ∈ B \ A, a < b

/-- A family `F ⊆ ([n] choose k)` is L-initial iff it is downward-closed under `≺_L`
(equivalently, it consists of the first `|F|` k-subsets in lexicographic order). -/
def IsLInitial (n k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  F ⊆ Finset.powersetCard k (Finset.univ : Finset (Fin n)) ∧
  ∀ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    ∀ B ∈ F, lexLt A B → A ∈ F

/-- Lemma 2.1 of arXiv:2009.09396v2 (p. 3):
For positive integers n, k, l with n ≥ k + l and any i ∈ {1, ..., k},
R_i^(k) is the largest k-uniform family cross-intersecting with P_i^(l) and vice versa,
and both R_i^(k) and P_i^(l) are L-initial. -/
def claim_1 : Prop :=
  ∀ (n k l i : ℕ), 1 ≤ k → 1 ≤ l → k + l ≤ n → 1 ≤ i → i ≤ k →
    let P := familyP n l i
    let R := familyR n k i
    (∀ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      A ∈ R ↔ ∀ B ∈ P, (A ∩ B).Nonempty) ∧
    (∀ B ∈ Finset.powersetCard l (Finset.univ : Finset (Fin n)),
      B ∈ P ↔ ∀ A ∈ R, (A ∩ B).Nonempty) ∧
    IsLInitial n k R ∧
    IsLInitial n l P

end Audit.A4123s4
