import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Multiset.Filter
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s40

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

/-- Independence number `α(H[W])` of the subhypergraph induced by `W ⊆ Fin v`. -/
noncomputable def inducedIndepNum {v : ℕ} (E : Multiset (Finset (Fin v))) (W : Finset (Fin v)) :
    ℕ :=
  (W.powerset.filter (IsIndepHyper E)).sup Finset.card

/-- Probability that the `q`-random subset `V_q` of `Fin v` satisfies property `P`. -/
noncomputable def probSubset (v : ℕ) (q : ℝ) (P : Finset (Fin v) → Prop) : ℝ :=
  ∑ W : Finset (Fin v), if P W then q ^ W.card * (1 - q) ^ (v - W.card) else 0

/-- Definition 5.1 of arXiv:1204.6530v2: a sequence of hypergraphs `H` is `α`-dense. -/
def IsAlphaDense (v : ℕ → ℕ) (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))) (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ U : Finset (Fin (v n)),
          (α + δ) * (v n : ℝ) ≤ (U.card : ℝ) →
          ε * ((H n).card : ℝ) ≤ (inducedMultiEdges (H n) U : ℝ)

/-- Section 5 remark following Theorem 5.2 of arXiv:1204.6530v2 (exponential probability bound):
Under the hypotheses of Theorem 5.2, for every `δ > 0` there exist constants `C > 0` and
`γ > 0` such that whenever `q_n ≥ C * p_n` eventually and `q_n * v(H_n) → ∞`, for all
sufficiently large `n`, the failure probability
`Pr(α(H_n[V(H_n)_{q_n}]) > (α + δ) * q_n * v(H_n))` is at most `exp(-γ * p_n * v(H_n))`. -/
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
            ∃ γ : ℝ, 0 < γ ∧
              ∀ q : ℕ → ℝ, (∀ n : ℕ, 0 ≤ q n ∧ q n ≤ 1) →
                (∀ᶠ n : ℕ in Filter.atTop, C * p n ≤ q n) →
                Filter.Tendsto (fun n : ℕ => q n * (v n : ℝ)) Filter.atTop Filter.atTop →
                ∀ᶠ n : ℕ in Filter.atTop,
                  probSubset (v n) (q n)
                    (fun W => (α + δ) * q n * (v n : ℝ) < (inducedIndepNum (H n) W : ℝ)) ≤
                    Real.exp (-γ * p n * (v n : ℝ))

end Audit.A4253s40
