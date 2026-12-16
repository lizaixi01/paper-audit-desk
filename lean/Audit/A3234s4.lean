import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s4

open Finset Classical

noncomputable def indepCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (univ.powerset.filter
    (fun s : Finset V => s.card = k ∧ (s : Set V).Pairwise (fun a b => ¬ G.Adj a b))).card

noncomputable def matchCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.edgeFinset.powerset.filter
    (fun s : Finset (Sym2 V) => s.card = k ∧
      ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ∀ v : V, v ∈ e → v ∈ f → False)).card

def Hdn (d n : ℕ) : SimpleGraph (Fin (n / (2 * d)) × (Bool × Fin d)) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∧ x.2.1 ≠ y.2.1

def claim_1 : Prop :=
  ∀ (d n k : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → (∀ v : V, G.degree v = d) → 2 * d ∣ n →
    (indepCount G k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * (indepCount (Hdn d n) k : ℝ) ∧
    (matchCount G k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * (matchCount (Hdn d n) k : ℝ)

end Audit.A3234s4
