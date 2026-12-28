import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s66

def outerProduct {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x i * y j

def isRankOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x y : Fin n → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ M = outerProduct x y

def bipartiteAdj {n : ℕ} (Ω : Set (Fin n × Fin n)) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | Sum.inl i, Sum.inr j => (i, j) ∈ Ω
  | Sum.inr j, Sum.inl i => (i, j) ∈ Ω
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

def bipartiteConnected {n : ℕ} (Ω : Set (Fin n × Fin n)) : Prop :=
  ∀ v w : Fin n ⊕ Fin n, Relation.ReflTransGen (bipartiteAdj Ω) v w

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (Ω : Set (Fin n × Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
    ¬ bipartiteConnected Ω → isRankOne M →
      ∃ M' : Matrix (Fin n) (Fin n) ℝ,
        isRankOne M' ∧ M' ≠ M ∧
          ∀ (i j : Fin n), (i, j) ∈ Ω → M' i j = M i j

end Audit.A10219s66
