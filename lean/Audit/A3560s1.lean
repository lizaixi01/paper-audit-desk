import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s1

structure PaperGraph (n : ℕ) where
  edges : Fin n → Fin n → ℕ
  symmetric : ∀ i j, edges i j = edges j i
  loopless : ∀ i, edges i i = 0
  connected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < edges a b) i j

def PaperGraph.degree {n : ℕ} (G : PaperGraph n) (i : Fin n) : ℕ :=
  ∑ j, G.edges i j

def PaperGraph.Q {n : ℕ} (G : PaperGraph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (G.degree i : ℝ) else -(G.edges i j : ℝ)

def PaperGraph.degreeSum {n : ℕ} (D : Fin n → ℤ) : ℤ :=
  ∑ i, D i

noncomputable def PaperGraph.energyPairing {n : ℕ} (G : PaperGraph n)
    (L : Matrix (Fin n) (Fin n) ℝ) (D E : Fin n → ℤ) : ℝ :=
  ∑ i, (D i : ℝ) * ∑ j, L i j * (E j : ℝ)

noncomputable def PaperGraph.energy {n : ℕ} (G : PaperGraph n)
    (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℤ) : ℝ :=
  PaperGraph.energyPairing G L D D

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : PaperGraph n) (L : Matrix (Fin n) (Fin n) ℝ),
    G.Q * L * G.Q = G.Q →
    ∀ D : Fin n → ℤ,
      PaperGraph.degreeSum D = 0 →
      (0 ≤ PaperGraph.energy G L D ∧
        (PaperGraph.energy G L D = 0 ↔ D = 0))

end Audit.A3560s1
