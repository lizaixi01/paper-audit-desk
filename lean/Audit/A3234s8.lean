import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s8

open scoped Classical
open Finset

noncomputable def indepFamily (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  univ.powerset.filter (fun s => (s : Set V).Pairwise (fun a b => ¬ G.Adj a b))

noncomputable def indepPoly (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : ℝ) : ℝ :=
  ∑ I ∈ indepFamily V G, lam ^ I.card

noncomputable def hcProb (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : ℝ) (E : Finset V → Prop) : ℝ :=
  (∑ I ∈ (indepFamily V G).filter (fun I => E I), lam ^ I.card) / indepPoly V G lam

noncomputable def occProb (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : ℝ) (v : V) : ℝ :=
  hcProb V G lam (fun I => v ∈ I)

noncomputable def uncProb (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : ℝ) (v : V) : ℝ :=
  hcProb V G lam (fun I => ∀ w ∈ I, ¬ G.Adj v w)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E O : Finset V),
    Disjoint E O → E ∪ O = univ →
    (∀ a ∈ E, ∀ b ∈ E, ¬ G.Adj a b) →
    (∀ a ∈ O, ∀ b ∈ O, ¬ G.Adj a b) →
    ∀ (r : ℕ), 2 ≤ r → ∀ (u : Fin r → V), (∀ i, u i ∈ E) →
    ∀ lam : ℝ, 0 ≤ lam →
      (∏ i : Fin r, occProb V G lam (u i) ≤
        hcProb V G lam (fun I => ∀ i : Fin r, u i ∈ I)) ∧
      (∏ i : Fin r, uncProb V G lam (u i) ≤
        hcProb V G lam (fun I => ∀ i : Fin r, ∀ w ∈ I, ¬ G.Adj (u i) w)) ∧
      (0 < lam → (∃ i j : Fin r, i ≠ j ∧ u i ≠ u j ∧ G.Reachable (u i) (u j)) →
        (∏ i : Fin r, occProb V G lam (u i) <
          hcProb V G lam (fun I => ∀ i : Fin r, u i ∈ I)) ∧
        (∏ i : Fin r, uncProb V G lam (u i) <
          hcProb V G lam (fun I => ∀ i : Fin r, ∀ w ∈ I, ¬ G.Adj (u i) w)))

end Audit.A3234s8
