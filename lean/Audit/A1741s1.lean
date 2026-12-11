import Mathlib

set_option autoImplicit false

namespace Audit.A1741s1

noncomputable def graphMaxDeg {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v => Nat.card (Subtype fun u => H.Adj v u)

def hasMonoCopy {V : Type*} (H : SimpleGraph V) (N : ℕ) (G : SimpleGraph (Fin N)) : Prop :=
  ∃ f : V ↪ Fin N,
    (∀ u v, H.Adj u v → G.Adj (f u) (f v)) ∨
      ∀ u v, H.Adj u v → ¬ G.Adj (f u) (f v)

def isRamseyFor {V : Type*} (H : SimpleGraph V) (N : ℕ) : Prop :=
  0 < N ∧ ∀ G : SimpleGraph (Fin N), hasMonoCopy H N G

noncomputable def ramseyNumberOf {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf { N | isRamseyFor H N }

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (V : Type) [Fintype V] (H : SimpleGraph V) (Δ : ℕ),
    Fintype.card V = n → graphMaxDeg H = Δ →
      (ramseyNumberOf H : ℝ) ≤ (2 : ℝ) ^ (c * (Δ : ℝ) * Real.logb 2 (Δ : ℝ)) * (n : ℝ)

end Audit.A1741s1
