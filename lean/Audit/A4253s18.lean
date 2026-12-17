import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Filter

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s18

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

/-- Theorem 2.2 of arXiv:1204.6530v2:
For every k ≥ 1 and all c > 0, ε > 0, there exists C > 0 such that for any k-uniform
multi-hypergraph H on Fin n, increasing family F of subsets with |A| ≥ ε n and
e(H[A]) ≥ ε e(H) for all A ∈ F, and p ∈ (0, 1) with Δ_ℓ(H) ≤ c * p^(ℓ-1) * e(H) / n
for every 1 ≤ ℓ ≤ k, there exist a family S of subsets of size ≤ C * p * n and functions
f : S → Fᶜ and g : I(H) → S with g(I) ⊆ I and I \ g(I) ⊆ f(g(I)) for all I ∈ I(H). -/
def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ c ε : ℝ, 0 < c → 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (E : Multiset (Finset (Fin n))),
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

end Audit.A4253s18
