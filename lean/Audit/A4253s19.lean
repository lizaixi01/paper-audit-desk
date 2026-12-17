import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Filter

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s19

/-- A family of vertex subsets is increasing (closed under supersets). -/
def IsIncreasing {n : ℕ} (F : Set (Finset (Fin n))) : Prop :=
  ∀ A B : Finset (Fin n), A ∈ F → A ⊆ B → B ∈ F

/-- Number of edges of a multi-hypergraph `E` contained in `A`, counted with multiplicity. -/
def inducedMultiEdges {n : ℕ} (E : Multiset (Finset (Fin n))) (A : Finset (Fin n)) : ℕ :=
  (E.filter (fun e => e ⊆ A)).card

/-- Degree of a vertex subset `T` in a multi-hypergraph `E`, counted with multiplicity. -/
def multiDeg {n : ℕ} (E : Multiset (Finset (Fin n))) (T : Finset (Fin n)) : ℕ :=
  (E.filter (fun e => T ⊆ e)).card

/-- A subset `I` is independent in `E` if it contains no edge of `E`. -/
def IsIndepHyper {n : ℕ} (E : Multiset (Finset (Fin n))) (I : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ¬ (e ⊆ I)

/-- Conclusion of Theorem 2.2 of arXiv:1204.6530v2 for parameters `k, c, ε, C`. -/
def MainThmConclusion (k : ℕ) (c ε C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (E : Multiset (Finset (Fin n))),
      (∀ e ∈ E, e.card = k) →
      ∀ F : Set (Finset (Fin n)),
        IsIncreasing F →
        (∀ A ∈ F, ε * (n : ℝ) ≤ (A.card : ℝ)) →
        (∀ A ∈ F, ε * (E.card : ℝ) ≤ (inducedMultiEdges E A : ℝ)) →
        ∀ p : ℝ, 0 < p → p < 1 →
          (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
            ∀ T : Finset (Fin n), T.card = ℓ →
              (multiDeg E T : ℝ) ≤ c * p ^ (ℓ - 1) * ((E.card : ℝ) / (n : ℝ))) →
          ∃ (Sfam : Finset (Finset (Fin n)))
            (f : Finset (Fin n) → Finset (Fin n))
            (g : Finset (Fin n) → Finset (Fin n)),
            (∀ S ∈ Sfam, (S.card : ℝ) ≤ C * p * (n : ℝ)) ∧
            (∀ S ∈ Sfam, f S ∉ F) ∧
            (∀ I : Finset (Fin n), IsIndepHyper E I →
              g I ∈ Sfam ∧ g I ⊆ I ∧ I \ g I ⊆ f (g I))

/-- Section 2 remark following Theorem 2.2 of arXiv:1204.6530v2:
The constant C in Theorem 2.2 has at most a polynomial dependence on 1/ε. -/
def claim_1 : Prop :=
  ∀ (k : ℕ) (c : ℝ), 0 < c →
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ C : ℝ, 0 < C ∧ C ≤ A * ε ^ (-B) ∧ MainThmConclusion k c ε C

end Audit.A4253s19
