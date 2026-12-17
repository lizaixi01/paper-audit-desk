import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Multiset.Filter
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s45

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

/-- Probability that the `q`-random subset `V_q` of `Fin v` satisfies property `P`. -/
noncomputable def probSubset (v : ℕ) (q : ℝ) (P : Finset (Fin v) → Prop) : ℝ :=
  ∑ W : Finset (Fin v), if P W then q ^ W.card * (1 - q) ^ (v - W.card) else 0

/-- Definition 6.1 of arXiv:1204.6530v2: a sequence of hypergraphs H is (α, B)-stable. -/
def IsAlphaBStable (v : ℕ → ℕ) (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))) (α : ℝ)
    (B : ∀ n : ℕ, Set (Finset (Fin (v n)))) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ U : Finset (Fin (v n)),
          (α - ε) * (v n : ℝ) ≤ (U.card : ℝ) →
          ε * ((H n).card : ℝ) ≤ (inducedMultiEdges (H n) U : ℝ) ∨
            ∃ D ∈ B n, ((U \ D).card : ℝ) ≤ δ * (v n : ℝ)

/-- Theorem 6.2 of arXiv:1204.6530v2 (random stability transference theorem):
For any (α, B)-stable sequence H of k-uniform multi-hypergraphs (α ∈ (0, 1))
satisfying the codegree bound Δ_ℓ(H_n) ≤ c * p_n^(ℓ - 1) * e(H_n) / v(H_n) for all
ℓ ∈ [k] and sufficiently large n, for every δ > 0 there exist ε > 0 and C > 0
such that whenever q_n ≥ C * p_n eventually and q_n * v(H_n) → ∞, asymptotically
almost surely every independent set I ⊆ V(H_n)_{q_n} with |I| ≥ (α - ε) * q_n * v(H_n)
satisfies |I \ D| < δ * q_n * v(H_n) for some D ∈ B_n. -/
def claim_1 : Prop :=
  ∀ (k : ℕ) (v : ℕ → ℕ), (∀ n : ℕ, 0 < v n) →
    ∀ (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))),
      (∀ n : ℕ, ∀ e ∈ H n, e.card = k) →
      ∀ (α : ℝ), 0 < α → α < 1 →
      ∀ (c : ℝ), 0 < c →
      ∀ (p : ℕ → ℝ), (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
        (∀ᶠ n : ℕ in Filter.atTop,
          ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
            ∀ T : Finset (Fin (v n)), T.card = ℓ →
              (multiDeg (H n) T : ℝ) ≤ c * (p n) ^ (ℓ - 1) * (((H n).card : ℝ) / (v n : ℝ))) →
        ∀ (B : ∀ n : ℕ, Set (Finset (Fin (v n)))),
          IsAlphaBStable v H α B →
          ∀ δ : ℝ, 0 < δ →
            ∃ ε : ℝ, 0 < ε ∧
              ∃ C : ℝ, 0 < C ∧
                ∀ q : ℕ → ℝ, (∀ n : ℕ, 0 ≤ q n ∧ q n ≤ 1) →
                  (∀ᶠ n : ℕ in Filter.atTop, C * p n ≤ q n) →
                  Filter.Tendsto (fun n : ℕ => q n * (v n : ℝ)) Filter.atTop Filter.atTop →
                  Filter.Tendsto
                    (fun n : ℕ =>
                      probSubset (v n) (q n)
                        (fun W =>
                          ∀ I : Finset (Fin (v n)), I ⊆ W → IsIndepHyper (H n) I →
                            (α - ε) * q n * (v n : ℝ) ≤ (I.card : ℝ) →
                            ∃ D ∈ B n, ((I \ D).card : ℝ) < δ * q n * (v n : ℝ)))
                    Filter.atTop (nhds 1)

end Audit.A4253s45
