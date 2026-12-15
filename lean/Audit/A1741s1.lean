import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1741s1

noncomputable def HasMaximumDegree {V : Type*} [Fintype V]
    (H : SimpleGraph V) (Δ : ℕ) : Prop := by
  classical
  exact Finset.sup Finset.univ
    (fun v => (Finset.univ.filter (H.Adj v)).card) = Δ

def MonochromaticCopy {V W : Type*} [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) (q : Bool)
    (col : W → W → Bool) (f : V → W) : Prop :=
  Function.Injective f ∧
    ∀ u v, H.Adj u v → G.Adj (f u) (f v) ∧ col (f u) (f v) = q

def CompleteRamseyProperty {V : Type*} (H : SimpleGraph V) (N : ℕ) : Prop :=
  0 < N ∧ ∀ col : Fin N → Fin N → Bool,
    ∃ q : Bool, ∃ f : V → Fin N,
      MonochromaticCopy H (⊤ : SimpleGraph (Fin N)) q col f

noncomputable def ramseyNumber {V : Type*} (H : SimpleGraph V) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, CompleteRamseyProperty H N then Nat.find h else 0

def claim_1 : Prop :=
  ∃ c : ℝ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (n Δ : ℕ),
    Fintype.card V = n → HasMaximumDegree H Δ →
      (ramseyNumber H : ℝ) ≤
        (2 : ℝ) ^ (c * (Δ : ℝ) * Real.logb 2 (Δ : ℝ)) * (n : ℝ)

end Audit.A1741s1
