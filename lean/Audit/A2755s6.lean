import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2755s6

noncomputable def IsK {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (P : Finset V) : Prop := by
  classical
  exact ∀ u ∈ P, (P.filter (fun v => v ≠ u ∧ ¬ G.Adj u v)).card ≤ k

noncomputable def LaterNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder V] (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun b => a < b ∧ (G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b))

noncomputable def SeedVertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder V] (a : V) : Finset V := by
  classical
  exact insert a (LaterNeighbors G a)

noncomputable def CommonCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder V] (a u v : V) : ℕ := by
  classical
  let Vi := SeedVertices G a
  let Cs := Finset.univ.filter (fun b => a < b ∧ G.Adj a b)
  exact ((Vi.filter (G.Adj u)) ∩ (Vi.filter (G.Adj v)) ∩ Cs).card

noncomputable def MaximalLeded {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LinearOrder V] (k : ℕ) (a : V) (P : Finset V) : Prop := by
  classical
  exact IsK G k P ∧ a ∈ P ∧
    (∀ u ∈ P, u ≠ a → a < u) ∧
    ¬ ∃ Q : Finset V,
      P ⊂ Q ∧ IsK G k Q ∧ a ∈ Q ∧
      (∀ u ∈ Q, u ≠ a → a < u)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [LinearOrder V]
    (a : V) (S : Finset V) (k l : ℕ) (u v : V),
    S ⊆ LaterNeighbors G a →
    S.card ≤ k - 1 →
    0 < k → 2 * k - 1 ≤ l →
    u ∈ S → v ∈ S → u ≠ v →
    let common : ℤ := CommonCount G a u v
    let threshold : ℤ := (l : ℤ) - 2 * k - max ((k : ℤ) - 3) 0
    let threshold' : ℤ := (l : ℤ) - 2 * k + 2 - max ((k : ℤ) - 3) 0
    ((G.Adj u v ∧ common < threshold) ∨
      (¬ G.Adj u v ∧ common < threshold')) →
    ¬ ∃ P : Finset V,
      IsK G k P ∧ MaximalLeded G k a P ∧
      l ≤ P.card ∧ insert a S ⊆ P

end Audit.A2755s6
