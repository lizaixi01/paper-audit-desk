import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s6

def adjacencyM (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def mu (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | (Matrix.charpoly (adjacencyM n G)).eval x = 0}

def isRPartite (n : ℕ) (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ f : Fin n → Fin r, ∀ u v : Fin n, G.Adj u v → f u ≠ f v

def isTuran (n : ℕ) (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ f : Fin n → Fin r,
    (∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, f u ≠ f v → G.Adj u v) ∧
    (∀ i j : Fin r,
      abs ((Fintype.card {v : Fin n // f v = i} : ℤ) -
           (Fintype.card {v : Fin n // f v = j} : ℤ)) ≤ 1)

def claim_1 : Prop :=
  ∀ (n r : ℕ), n > 0 → r > 0 →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    isRPartite n G r →
    (¬ isTuran n G r) →
    ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      isTuran n T r → mu n G < mu n T

end Audit.A3835s6
