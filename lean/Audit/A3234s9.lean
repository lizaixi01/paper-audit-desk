import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s9

def graphH (d n : ℕ) : SimpleGraph (Fin (n / (2 * d)) × Bool × Fin d) where
  Adj u v := u.1 = v.1 ∧ u.2.1 ≠ v.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

open Classical in
noncomputable def indepSets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y)

open Classical in
noncomputable def indepCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  ((indepSets G).filter (fun s => s.card = k)).card

open Classical in
noncomputable def indepPoly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : ℝ) : ℝ :=
  ∑ s ∈ indepSets G, lam ^ s.card

open Classical in
noncomputable def matchings {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  ((Finset.univ : Finset (Sym2 V)).filter (fun e => e ∈ G.edgeSet)).powerset.filter
    (fun M => ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)

open Classical in
noncomputable def matchingCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  ((matchings G).filter (fun M => M.card = k)).card

open Classical in
noncomputable def matchingPoly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : ℝ) : ℝ :=
  ∑ M ∈ matchings G, lam ^ M.card

def claim_1 : Prop :=
  ∀ (d n k : ℕ), 0 < d → 2 * d ∣ n → 1 ≤ k → k ≤ n / 2 →
    (∃ lam : ℝ, 0 < lam ∧
      (indepCount (graphH d n) k : ℝ) * lam ^ k / indepPoly (graphH d n) lam >
        1 / (2 * Real.sqrt (n : ℝ))) ∧
    (∃ lam : ℝ, 0 < lam ∧
      (matchingCount (graphH d n) k : ℝ) * lam ^ k / matchingPoly (graphH d n) lam >
        1 / (2 * Real.sqrt (n : ℝ)))

end Audit.A3234s9
