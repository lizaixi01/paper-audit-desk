import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1746s2

open Classical

noncomputable def vertexDeg {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => G.Adj i j)).card

noncomputable def somborMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j =>
    if G.Adj i j then Real.sqrt ((vertexDeg G i : ℝ) ^ 2 + (vertexDeg G j : ℝ) ^ 2) else 0)

def isBipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → f u ≠ f v

noncomputable def graphEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

noncomputable def kMatchings {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n × Fin n)) :=
  (graphEdges G).powerset.filter (fun β =>
    β.card = k ∧
      ∀ e₁ ∈ β, ∀ e₂ ∈ β, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

noncomputable def edgeSO {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n × Fin n) : ℝ :=
  (Real.sqrt ((vertexDeg G e.1 : ℝ) ^ 2 + (vertexDeg G e.2 : ℝ) ^ 2)) ^ 2

noncomputable def matchingSO {n : ℕ} (G : SimpleGraph (Fin n)) (β : Finset (Fin n × Fin n)) : ℝ :=
  Finset.prod β (fun e => edgeSO G e)

noncomputable def bSombor {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  if k = 0 then 1 else Finset.sum (kMatchings G k) (fun β => matchingSO G β)

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    isBipartite G →
      ∀ (x : ℝ),
        (x • (1 : Matrix (Fin n) (Fin n) ℝ) - somborMatrix G).det =
          Finset.sum (Finset.range (n / 2 + 1)) (fun k =>
            (-1 : ℝ) ^ k * bSombor G k * x ^ (n - 2 * k))

end Audit.A1746s2
