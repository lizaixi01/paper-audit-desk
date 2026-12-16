import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3622s38

def ContainsBook (V : Type*) (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ a b : V, G.Adj a b ∧ ∃ s : Finset V, s.card = m ∧ a ∉ s ∧ b ∉ s ∧
    ∀ v ∈ s, G.Adj a v ∧ G.Adj b v

def ContainsK2l (V : Type*) (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ a b : V, a ≠ b ∧ ∃ s : Finset V, s.card = m ∧ a ∉ s ∧ b ∉ s ∧
    ∀ v ∈ s, G.Adj a v ∧ G.Adj b v

def GammaFinset (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter (fun v => G.Adj u v)

def DegG (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : ℕ :=
  (GammaFinset V G u).card

def EdgeBetween (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℤ :=
  (((A ×ˢ B).filter (fun p : V × V => G.Adj p.1 p.2)).card : ℤ)

def claim_1 : Prop :=
  ∀ (n k l : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    k ≤ l →
    ¬ ContainsBook (Fin n) G (k + 1) →
    ¬ ContainsK2l (Fin n) G (l + 1) →
    ∀ u : Fin n,
      let A := GammaFinset (Fin n) G u
      let B := Finset.univ \ (GammaFinset (Fin n) G u ∪ {u})
      (∑ v ∈ A, ((DegG (Fin n) G v : ℤ) - (k : ℤ) - 1))
        ≤ (∑ v ∈ A, (((GammaFinset (Fin n) G v ∩ B).card : ℤ))) ∧
      (∑ v ∈ A, (((GammaFinset (Fin n) G v ∩ B).card : ℤ)))
        = EdgeBetween (Fin n) G A B ∧
      EdgeBetween (Fin n) G A B
        = (∑ v ∈ A, (((GammaFinset (Fin n) G v ∩ A).card : ℤ))) ∧
      (∑ v ∈ A, (((GammaFinset (Fin n) G v ∩ A).card : ℤ)))
        ≤ (((n : ℤ) - (DegG (Fin n) G u : ℤ) - 1) * (l : ℤ))

end Audit.A3622s38
