import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10317s2

open Classical

def isCopy {VH V : Type} (H : SimpleGraph VH) (G : SimpleGraph V)
    (p : Finset V × Finset (Sym2 V)) : Prop :=
  ∃ φ : VH → V,
    Function.Injective φ ∧
    (∀ u v : VH, H.Adj u v → G.Adj (φ u) (φ v)) ∧
    (∀ x : V, x ∈ p.1 ↔ ∃ u : VH, φ u = x) ∧
    (∀ e : Sym2 V, e ∈ p.2 ↔ ∃ u v : VH, H.Adj u v ∧ e = s(φ u, φ v))

noncomputable def numCopies {VH V : Type} [Fintype V]
    (H : SimpleGraph VH) (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (isCopy H G)).card

def isEdgePartitionedByCopies {VH V : Type} (H : SimpleGraph VH) (G : SimpleGraph V)
    (m : ℕ) : Prop :=
  ∃ PE : Finset (Finset (Sym2 V)),
    PE.card = m ∧
    (∀ E₀ ∈ PE, E₀.Nonempty) ∧
    (∀ E₁ ∈ PE, ∀ E₂ ∈ PE, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
    (∀ e : Sym2 V, e ∈ G.edgeSet ↔ ∃ E₀ ∈ PE, e ∈ E₀) ∧
    (∀ E₀ ∈ PE, ∃ V₀ : Finset V, isCopy H G (V₀, E₀))

def isPartition {V : Type} (P : Finset (Finset V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  (∀ v : V, ∃ A ∈ P, v ∈ A)

def isRefinement {V : Type} (Q P : Finset (Finset V)) : Prop :=
  ∀ B ∈ Q, ∃ A ∈ P, B ⊆ A

noncomputable def edgeCount {V : Type} (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ((Finset.product A B).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def edgeDensity {V : Type} (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  (edgeCount G A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

noncomputable def entropyFn (x : ℝ) : ℝ :=
  if 0 < x then x * Real.log x else 0

noncomputable def pairEntropy {V : Type} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) : ℝ :=
  ((A.card : ℝ) * (B.card : ℝ) / (Fintype.card V : ℝ) ^ 2) *
    entropyFn (edgeDensity G A B)

noncomputable def partsEntropy {V : Type} [Fintype V] (G : SimpleGraph V)
    (PA PB : Finset (Finset V)) : ℝ :=
  Finset.sum PA (fun A => Finset.sum PB (fun B => pairEntropy G A B))

def claim_1 : Prop :=
  ∀ (h : ℕ) {VH : Type} [Fintype VH] (H : SimpleGraph VH),
    Fintype.card VH = h →
    ∀ (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ∀ (ε₀ : ℝ),
        (∃ m : ℕ, (m : ℝ) = ε₀ * (n : ℝ) ^ 2 ∧ isEdgePartitionedByCopies H G m) →
        ∀ (n₀ : ℕ), 0 < n₀ → (n₀ : ℝ) ≤ (ε₀ / 4) * (n : ℝ) →
          ∀ (T : ℕ) (P : Finset (Finset V)),
            isPartition P →
            P.card ≤ T →
            (∀ A ∈ P, A.card ≤ n₀) →
            ((Finset.univ.filter (fun v : V => ¬ (∃ A ∈ P, v ∈ A ∧ A.card = n₀))).card : ℝ) ≤
              (ε₀ / 8) * (n : ℝ) →
            (numCopies H G : ℝ) ≤
              (2 : ℝ) ^ (-(((40 : ℝ) / ε₀) ^ (h ^ 2))) * (T : ℝ) ^ (-(h : ℤ)) * (n : ℝ) ^ h →
            ∃ P' : Finset (Finset V),
              isPartition P' ∧
              isRefinement P' P ∧
              (P'.card : ℝ) ≤
                ((2 : ℝ) ^ ((2 : ℝ) ^ (((50 : ℝ) / ε₀) ^ (h ^ 2)))) ^ T ∧
              partsEntropy G P' P' ≥
                partsEntropy G P P + ε₀ / (4 * (h : ℝ) ^ 2) ∧
              ∃ r : ℕ,
                ((Finset.univ.filter (fun v : V => ¬ (∃ A ∈ P', v ∈ A ∧ A.card = r))).card : ℝ) ≤
                  (ε₀ / 8) * (n : ℝ) ∧
                ∀ A ∈ P', A.card ≠ r → A.card < r

end Audit.A10317s2
