import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Filter

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s20

/-- Degree of a vertex subset T in a multi-hypergraph E, counted with multiplicity. -/
def multiDeg {n : ℕ} (E : Multiset (Finset (Fin n))) (T : Finset (Fin n)) : ℕ :=
  (E.filter (fun e => T ⊆ e)).card

/-- A vertex subset I is independent in E if it contains no edge of E. -/
def IsIndepHyper {n : ℕ} (E : Multiset (Finset (Fin n))) (I : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ¬ (e ⊆ I)

/-- Proposition 3.1 of arXiv:1204.6530v2:
For every integer k and positive c, there exists δ > 0 such that for every p ∈ (0, 1)
and every k-uniform multi-hypergraph E on n > 0 vertices satisfying
Δ_ℓ(E) ≤ c * p^(ℓ - 1) * e(E) / n for all ℓ ∈ [k], there exist a family Sfam of vertex
subsets of size at most (k - 1) * p * n and functions f₀, g₀ such that for every
independent set I of E, g₀(I) ∈ Sfam, g₀(I) ⊆ I ⊆ f₀(g₀(I)) ∪ g₀(I),
|f₀(g₀(I))| ≤ (1 - δ) * n, and g₀ satisfies the consistency condition:
if g₀(I) ⊆ I' and g₀(I') ⊆ I for independent sets I, I', then g₀(I) = g₀(I'). -/
def claim_1 : Prop :=
  ∀ (k : ℕ) (c : ℝ), 0 < c →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (E : Multiset (Finset (Fin n))),
          (∀ e ∈ E, e.card = k) →
          ∀ (p : ℝ), 0 < p → p < 1 →
            (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
              ∀ T : Finset (Fin n), T.card = ℓ →
                (multiDeg E T : ℝ) ≤ c * p ^ (ℓ - 1) * ((E.card : ℝ) / (n : ℝ))) →
            ∃ (Sfam : Finset (Finset (Fin n)))
              (f₀ : Finset (Fin n) → Finset (Fin n))
              (g₀ : Finset (Fin n) → Finset (Fin n)),
              (∀ S ∈ Sfam, (S.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * p * (n : ℝ)) ∧
              (∀ I : Finset (Fin n), IsIndepHyper E I →
                g₀ I ∈ Sfam ∧ g₀ I ⊆ I ∧ I ⊆ f₀ (g₀ I) ∪ g₀ I ∧
                  ((f₀ (g₀ I)).card : ℝ) ≤ (1 - δ) * (n : ℝ)) ∧
              (∀ I I' : Finset (Fin n), IsIndepHyper E I → IsIndepHyper E I' →
                g₀ I ⊆ I' → g₀ I' ⊆ I → g₀ I = g₀ I')

end Audit.A4253s20
