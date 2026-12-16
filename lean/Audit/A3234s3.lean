import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s3

noncomputable def graphMatchings {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  open Classical in
  G.edgeFinset.powerset.filter fun H =>
    ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

noncomputable def matchingPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) : ℝ :=
  ∑ H ∈ graphMatchings G, x ^ H.card

noncomputable def edgeOccupancyFraction {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) : ℝ :=
  (∑ H ∈ graphMatchings G, (H.card : ℝ) * x ^ H.card) /
    ((G.edgeFinset.card : ℝ) * matchingPoly G x)

def kddGraph (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj u v := u.isLeft ≠ v.isLeft
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (d : ℕ) : DecidableRel (kddGraph d).Adj :=
  fun u v => inferInstanceAs (Decidable (u.isLeft ≠ v.isLeft))

def disjointUnionKdd (k d : ℕ) : SimpleGraph (Fin k × (Fin d ⊕ Fin d)) where
  Adj u v := u.1 = v.1 ∧ (kddGraph d).Adj u.2 v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (x : ℝ),
    G.IsRegularOfDegree d → 0 < x →
      edgeOccupancyFraction G x ≤ edgeOccupancyFraction (kddGraph d) x ∧
      (edgeOccupancyFraction G x = edgeOccupancyFraction (kddGraph d) x →
        ∃ k : ℕ, Nonempty (G ≃g disjointUnionKdd k d))

end Audit.A3234s3
