import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4259s1

private noncomputable def edgeDensity {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  letI := Classical.decRel G.Adj
  (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

private noncomputable def isEpsRegular {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B,
    ε * (A.card : ℝ) ≤ (A'.card : ℝ) →
    ε * (B.card : ℝ) ≤ (B'.card : ℝ) →
    |edgeDensity G A' B' - edgeDensity G A B| ≤ ε

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ (K : ℕ) (P : Fin K → Finset V),
          1 ≤ K ∧ K ≤ K₀ ∧
          (∀ i j : Fin K, i ≠ j → Disjoint (P i) (P j)) ∧
          (Finset.univ.biUnion P = Finset.univ) ∧
          (∀ i j : Fin K, (P i).card ≤ (P j).card + 1) ∧
          letI := Classical.decPred (fun ij : Fin K × Fin K => ¬ isEpsRegular G ε (P ij.1) (P ij.2))
          (((Finset.univ : Finset (Fin K × Fin K)).filter
            (fun ij => ¬ isEpsRegular G ε (P ij.1) (P ij.2))).card : ℝ) ≤
            ε * (K : ℝ) ^ 2

end Audit.A4259s1
