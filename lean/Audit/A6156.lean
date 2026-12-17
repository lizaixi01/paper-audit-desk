import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6156

/-!
Faithful formalization of printed Lemma 4.3 in arXiv 1107.1121
(Some new results in extremal graph theory), matching survey TeX at
main.tex around the unlabeled lemma after Lemma routl / Lemma 4.2.

Logarithm: survey does not fix the base. Nearby Lemma 4.2
pairs exp(c^{-r}) with log n, and the source lemma in arXiv 0707.3394
(Nik10, Lemma 5) writes ln throughout. We therefore read log as Real.log
(natural logarithm).

Exponent atom log α/2: survey TeX is 1-c logα/2. Nik10 applies the same
atom by writing ln α/2 = ln(1/(2r^{r+8})), so the paper treats it as
ln(α/2), not (ln α)/2. We follow that reading. The printed sign is minus.
Nik10's proof actually derives n^{1+c ln(α/2)}; the printed minus is kept
verbatim so the claim can be refuted later.

Contains means a not necessarily induced subgraph, with the stated part
placement S ⊂ A and T ⊂ B, expressed by IsCompleteBetween on those sets.
-/

open SimpleGraph

/-- Complete bipartite K_2(s,t) inside G with left class in A and right class in B. -/
def HasK2Parts {V : Type*} (G : SimpleGraph V) (A B : Finset V) (s t : ℕ) : Prop :=
  ∃ S T : Finset V, S ⊆ A ∧ T ⊆ B ∧ S.card = s ∧ T.card = t ∧ G.IsCompleteBetween S T

/-- Printed Lemma 4.3. -/
def claim_1 : Prop :=
  ∀ (α c : ℝ) (n m : ℕ),
    0 < α → α ≤ 1 →
    1 ≤ c * Real.log (n : ℝ) →
    c * Real.log (n : ℝ) ≤ (α * (m : ℝ)) / 2 + 1 →
    ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V),
      A.card = m →
      B.card = n →
      G.IsBipartiteWith (A : Set V) (B : Set V) →
      (α * (m : ℝ) * (n : ℝ) ≤ (G.edgeFinset.card : ℝ)) →
      ∃ t : ℕ,
        (n : ℝ) ^ (1 - c * Real.log (α / 2)) < (t : ℝ) ∧
          HasK2Parts G A B (Nat.floor (c * Real.log (n : ℝ))) t

end Audit.A6156
