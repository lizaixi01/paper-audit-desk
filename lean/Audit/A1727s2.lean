import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1727s2

def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1)}

def isClique {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

open Classical in
noncomputable def cliqueNum {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (isClique G)).sup Finset.card

open Classical in
noncomputable def edgeCliqueOrder {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun s => isClique G s ∧ i ∈ s ∧ j ∈ s)).sup Finset.card

open Classical in
noncomputable def weightEntry {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then
    (edgeCliqueOrder G i j : ℝ) / ((edgeCliqueOrder G i j : ℝ) - 1)
  else 0

noncomputable def F_G {n : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, z i * weightEntry G i j * z j

def supp {n : ℕ} (z : Fin n → ℝ) : Set (Fin n) :=
  {i | z i ≠ 0}

def isCompleteKPartite {V : Type*} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → Fin k, Function.Surjective f ∧ ∀ u v : V, H.Adj u v ↔ f u ≠ f v

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ω : ℕ),
    cliqueNum G = ω → 2 ≤ ω →
      ∀ z ∈ simplex n,
        F_G G z ≤ 1 ∧ (F_G G z = 1 ↔ isCompleteKPartite (G.induce (supp z)) ω)

end Audit.A1727s2
