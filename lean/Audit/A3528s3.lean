import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s3

open scoped Classical

def diameterEquals {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ u v, G.dist u v ≤ d) ∧ ∃ u v, G.dist u v = d

noncomputable def distanceRegular {V : Type} [Fintype V] (G : SimpleGraph V)
    (d : ℕ) (next prev : ℕ → ℕ) : Prop :=
  G.Connected ∧ diameterEquals G d ∧
  (∀ i ≤ d, ∀ u v, G.dist u v = i →
    (Finset.univ.filter (fun w => G.Adj v w ∧ G.dist u w = i+1)).card = next i) ∧
  (∀ i, 1 ≤ i → i ≤ d → ∀ u v, G.dist u v = i →
    (Finset.univ.filter (fun w => G.Adj v w ∧ G.dist u w = i-1)).card = prev i)

def completeCover {V : Type} [Fintype V] (G : SimpleGraph V) (n r : ℕ) : Prop :=
  ∃ p : V → Fin n,
    (∀ i : Fin n, (Finset.univ.filter (fun v => p v = i)).card = r) ∧
    (∀ u v, p u = p v → ¬ G.Adj u v) ∧
    (∀ i j : Fin n, i ≠ j →
      ∀ u, p u = i → ∃! v, p v = j ∧ G.Adj u v)

noncomputable def regularCover {V : Type} [Fintype V] (G : SimpleGraph V)
    (n r c : ℕ) : Prop :=
  completeCover G n r ∧ distanceRegular G 3
    (fun i => match i with | 0 => n-1 | 1 => (r-1)*c | 2 => 1 | _ => 0)
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => c | 3 => n-1 | _ => 0)

def secondDistance {V : Type} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.dist u v = 2
  symm := ⟨fun u v h => (SimpleGraph.dist_comm (G := G) (u := v) (v := u)).trans h⟩
  loopless := ⟨fun u h => by
    have eq : 0 = 2 := (SimpleGraph.dist_self (G := G) (v := u)).symm.trans h
    exact Nat.noConfusion eq⟩

def delta (n c : ℕ) : ℤ := (n:ℤ)-2*(c:ℤ)-2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ) (X : SimpleGraph (Fin m)) (c : ℕ),
    regularCover X n 2 c → ∃ c' : ℕ,
      delta n c' = -delta n c ∧ regularCover (secondDistance X) n 2 c'

end Audit.A3528s3
