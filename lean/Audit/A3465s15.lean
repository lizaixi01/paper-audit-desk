import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s15

open Finset
def book {V : Type} (G : SimpleGraph V) (k n : ℕ) : Prop := 
  ∃ S T : Finset V,S.card = k ∧ T.card = n ∧ Disjoint S T ∧
    G.IsClique (S : Set V) ∧ ∀ x ∈ S,∀ y ∈ T,G.Adj x y
def cycle {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop := 
  ∃ v : V,∃ w : G.Walk v v,w.IsCycle ∧ w.length = m
def twoConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop := 
  3 ≤ Fintype.card V ∧ ∀ v : V,(G.induce ({v}ᶜ : Set V)).Connected
def claim_1 : Prop := 
  ∀ n m : ℕ,1000 ≤ n → n + 2 ≤ m → (m:ℝ) ≤ (3 * (n:ℝ) + 1)/2 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
      (u : V) (A C : Finset V),
      Fintype.card V = 3 * n → n ≤ B.minDegree → ¬B.IsBipartite → ¬book Bᶜ 2 n →
      u ∉ A → u ∉ C → Disjoint A C → A ∪ C = univ.erase u →
      (B.induce (A : Set V)).Connected → (B.induce (C : Set V)).Connected →
      (∀ x ∈ A,∀ y ∈ C,¬B.Adj x y) →
      A.card ≤ C.card → n ≤ A.card → A.card ≤ m-1 → 3 * n-m ≤ C.card → C.card ≤ 2 * n-1 →
      ¬(B.induce (C : Set V)).IsBipartite → twoConnected (B.induce (C : Set V)) →
      cycle (B.induce (C : Set V)) m

end Audit.A3465s15
