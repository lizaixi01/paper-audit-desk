import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2686s3

/-- The Hermitian form ``x^{q+1} + y^{q+1} + z^{q+1}`` on ``Fin 3 → K``. -/
def hermForm {K : Type} [Field K] (q : ℕ) (v : Fin 3 → K) : K :=
  ∑ i, v i ^ (q + 1)

/-- A point of the projective plane (a one-dimensional subspace) lying on the
Hermitian unital, i.e. spanned by a nonzero vector vanishing under the form. -/
def isUnitalPoint {K : Type} [Field K] (q : ℕ) (P : Submodule K (Fin 3 → K)) : Prop :=
  ∃ v : Fin 3 → K, v ≠ 0 ∧ P = Submodule.span K {v} ∧ hermForm q v = 0

/-- A projective line: a proper submodule maximal among proper submodules,
i.e. a two-dimensional subspace of ``Fin 3 → K``. -/
def isLine {K : Type} [Field K] (L : Submodule K (Fin 3 → K)) : Prop :=
  L ≠ ⊤ ∧ ∀ M : Submodule K (Fin 3 → K), L ≤ M → M = L ∨ M = ⊤

/-- A secant of the Hermitian unital: a line meeting the unital in
exactly ``q + 1`` points. -/
def isSecant {K : Type} [Field K] (q : ℕ) (L : Submodule K (Fin 3 → K)) : Prop :=
  isLine L ∧
    Set.ncard {P : Submodule K (Fin 3 → K) | isUnitalPoint q P ∧ P ≤ L} = q + 1

/-- An O'Nan (Pasch) configuration: four distinct secants whose six pairwise
intersection points are distinct points of the unital. -/
def oNanConfig {K : Type} [Field K] (q : ℕ) : Prop :=
  ∃ L : Fin 4 → Submodule K (Fin 3 → K),
    (∀ i, isSecant q (L i)) ∧
    (∀ i j, i ≠ j → L i ≠ L j) ∧
    ∃ P : Fin 4 → Fin 4 → Submodule K (Fin 3 → K),
      (∀ i j, i ≠ j → isUnitalPoint q (P i j)) ∧
      (∀ i j, i ≠ j → P i j ≤ (L i) ⊓ (L j)) ∧
      (∀ i j, i ≠ j → P i j = P j i) ∧
      (∀ i j i' j', i ≠ j → i' ≠ j' → P i j = P i' j' →
        (i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))

def claim_1 : Prop :=
  ∀ (q : ℕ), (∃ p k : ℕ, p.Prime ∧ q = p ^ k) →
    ∀ (K : Type) [Field K] [Fintype K],
      Fintype.card K = q ^ 2 →
        ¬ oNanConfig (K := K) q

end Audit.A2686s3
