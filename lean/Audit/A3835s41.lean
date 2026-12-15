import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s41

noncomputable def adjMat (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

noncomputable def specRadius (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ (adjMat n G).mulVec v = r • v}

noncomputable def maxDeg (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Finset.sup Finset.univ (fun v => (Finset.univ.filter (fun w => G.Adj v w)).card)

def bookRel (k : ℕ) (u v : Fin (k + 2)) : Prop :=
  (u = 0 ∧ v = 1) ∨ ((u = 0 ∨ u = 1) ∧ 2 ≤ v.val)

def bookGraph (k : ℕ) : SimpleGraph (Fin (k + 2)) :=
  SimpleGraph.fromRel (bookRel k)

def bipRel (l : ℕ) (u v : Fin 2 ⊕ Fin (l + 1)) : Prop :=
  ∃ a b, u = Sum.inl a ∧ v = Sum.inr b

def bipGraph (l : ℕ) : SimpleGraph (Fin 2 ⊕ Fin (l + 1)) :=
  SimpleGraph.fromRel (bipRel l)

def containsSub {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ u v, H.Adj u v → G.Adj (f u) (f v)

def claim_1 : Prop :=
  ∀ (n k l Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    k ≤ l →
    maxDeg n G = Δ →
    ¬ containsSub (bookGraph (k + 1)) G →
    ¬ containsSub (bipGraph l) G →
    ∀ x : Fin n → ℝ, x ≠ 0 →
      (adjMat n G).mulVec x = specRadius n G • x →
      let C : Matrix (Fin n) (Fin n) ℝ :=
        (adjMat n G) ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) • (adjMat n G)
          - (((n : ℝ) - 1) * (l : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
      let lam : ℝ :=
        (specRadius n G) ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) * (specRadius n G)
          - ((n : ℝ) - 1) * (l : ℝ)
      C.mulVec x = lam • x

end Audit.A3835s41
