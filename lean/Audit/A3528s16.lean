import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s16

def AtDist {V : Type} (G : SimpleGraph V) (u v : V) (k : ℕ) : Prop :=
  (∃ w : G.Walk u v, w.length = k) ∧
  ∀ j : ℕ, (∃ w : G.Walk u v, w.length = j) → k ≤ j

noncomputable def NeighbourCountAtDist {V : Type} (G : SimpleGraph V) (u v : V) (k : ℕ) : ℕ :=
  Nat.card { w : V // G.Adj v w ∧ AtDist G u w k }

def IsDRCoverIndexed {V : Type} (G : SimpleGraph V) (n c : ℕ)
    (p : Fin n -> Fin 2 -> V) : Prop :=
  0 < n ∧
  Function.Bijective (fun q : Fin n × Fin 2 => p q.1 q.2) ∧
  (∀ i : Fin n, ¬ G.Adj (p i 0) (p i 1)) ∧
  (∀ (i j : Fin n), i ≠ j → ∀ a : Fin 2, ∃! b : Fin 2, G.Adj (p i a) (p j b)) ∧
  (∀ i : Fin n, AtDist G (p i 0) (p i 1) 3) ∧
  (∀ u v : V, ∃ k : ℕ, k ≤ 3 ∧ AtDist G u v k) ∧
  (∀ u v : V, AtDist G u v 0 →
    NeighbourCountAtDist G u v 1 = n - 1) ∧
  (∀ u v : V, AtDist G u v 1 →
    NeighbourCountAtDist G u v 0 = 1 ∧
    NeighbourCountAtDist G u v 2 = c) ∧
  (∀ u v : V, AtDist G u v 2 →
    NeighbourCountAtDist G u v 1 = c ∧
    NeighbourCountAtDist G u v 3 = 1) ∧
  (∀ u v : V, AtDist G u v 3 →
    NeighbourCountAtDist G u v 2 = n - 1 ∧
    NeighbourCountAtDist G u v 4 = 0)

def delta (n r c : ℕ) : ℤ :=
  (n : ℤ) - (r : ℤ) * (c : ℤ) - 2

noncomputable def BMatrix {V : Type} {n : ℕ} (G : SimpleGraph V)
    (p : Fin n -> Fin 2 -> V) : Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun i j =>
    if i = j then 0
    else if G.Adj (p i 0) (p j 0) then 1
    else -1

def IsHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, H i j = 1 ∨ H i j = -1) ∧
  H * Matrix.transpose H = 1 ∧
  Matrix.transpose H * H = 1

def HasConstantDiagonal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ d : ℤ, ∀ i : Fin n, H i i = d

def ForwardClaim : Prop :=
  ∀ (n c : ℕ) (V : Type) (G : SimpleGraph V)
    (p : Fin n -> Fin 2 -> V),
    IsDRCoverIndexed G n c p →
    delta n 2 c = -2 →
    let H := BMatrix G p + 1
    Matrix.transpose H = H ∧ IsHadamard H ∧ HasConstantDiagonal H

def ConverseClaim : Prop :=
  ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ),
    IsHadamard H →
    Matrix.transpose H = H →
    HasConstantDiagonal H →
    ∃ (V : Type) (G : SimpleGraph V)
      (p : Fin n -> Fin 2 -> V) (c : ℕ),
      2 * c = n ∧ IsDRCoverIndexed G n c p

def claim_1 : Prop :=
  ForwardClaim ∧ ConverseClaim

end Audit.A3528s16
