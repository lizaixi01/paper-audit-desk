import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s44

open scoped Classical

/-- Number of edges of a multi-hypergraph `E` contained in `U`, counted with multiplicity. -/
def inducedMultiEdges {v : ℕ} (E : Multiset (Finset (Fin v))) (U : Finset (Fin v)) : ℕ :=
  (E.filter (fun e => e ⊆ U)).card

/-- Degree of a vertex subset `T` in a multi-hypergraph `E`, counted with multiplicity. -/
def multiDeg {v : ℕ} (E : Multiset (Finset (Fin v))) (T : Finset (Fin v)) : ℕ :=
  (E.filter (fun e => T ⊆ e)).card

/-- A vertex subset `I` is independent in `E` if it contains no edge of `E`. -/
def IsIndepHyper {v : ℕ} (E : Multiset (Finset (Fin v))) (I : Finset (Fin v)) : Prop :=
  ∀ e ∈ E, ¬ (e ⊆ I)

/-- Number of independent sets of size `m` in `E`. -/
noncomputable def indepCount {v : ℕ} (E : Multiset (Finset (Fin v))) (m : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin v)).powersetCard m).filter (IsIndepHyper E)).card

/-- Definition 5.1 of arXiv:1204.6530v2: a sequence of hypergraphs `H` is `α`-dense. -/
def IsAlphaDense (v : ℕ → ℕ) (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))) (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ U : Finset (Fin (v n)),
          (α + δ) * (v n : ℝ) ≤ (U.card : ℝ) →
          ε * ((H n).card : ℝ) ≤ (inducedMultiEdges (H n) U : ℝ)

/-- Theorem 5.4 of arXiv:1204.6530v2 (counting analogue of Schacht's theorem):
For any `α`-dense sequence `H` of `k`-uniform multi-hypergraphs (`α ∈ [0, 1)`)
satisfying the codegree bound `Δ_ℓ(H_n) ≤ c * p_n^(ℓ - 1) * e(H_n) / v(H_n)` for all
`ℓ ∈ [k]` and sufficiently large `n`, for every `δ > 0` there exists `C > 0` such that
for all sufficiently large `n` and all `m ≥ C * p_n * v(H_n)`, the number of independent
sets of size `m` in `H_n` is at most `Nat.choose ⌊(α + δ) * v(H_n)⌋₊ m`. -/
def claim_1 : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ), (∀ n : ℕ, 0 < v n) →
    ∀ (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))),
      (∀ n : ℕ, ∀ e ∈ H n, e.card = k) →
      ∀ (α : ℝ), 0 ≤ α → α < 1 →
      ∀ (c : ℝ), 0 < c →
      ∀ (p : ℕ → ℝ), (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in Filter.atTop,
          ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
            ∀ T : Finset (Fin (v n)), T.card = ℓ →
              (multiDeg (H n) T : ℝ) ≤ c * (p n) ^ (ℓ - 1) * (((H n).card : ℝ) / (v n : ℝ))) →
        IsAlphaDense v H α →
        ∀ δ : ℝ, 0 < δ →
          ∃ C : ℝ, 0 < C ∧
            ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              ∀ m : ℕ, C * p n * (v n : ℝ) ≤ (m : ℝ) →
                indepCount (H n) m ≤ Nat.choose ⌊(α + δ) * (v n : ℝ)⌋₊ m

end Audit.A4253s44
