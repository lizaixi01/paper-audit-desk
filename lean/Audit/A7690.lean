import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7690

open Classical

noncomputable def aMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) : Matrix V V ℝ :=
  alpha • G.degMatrix ℝ + (1 - alpha) • G.adjMatrix ℝ

theorem aMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) :
    (aMatrix G alpha).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact ((SimpleGraph.isSymm_degMatrix ℝ G).smul alpha).add
    ((SimpleGraph.isSymm_adjMatrix (α := ℝ) G).smul (1 - alpha))

noncomputable def eigenSet {V : Type*} [Fintype V] (M : Matrix V V ℝ) : Set ℝ :=
  {mu : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ M.mulVec x = mu • x}

noncomputable def lambdaMax {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sSup (eigenSet M)

noncomputable def lambdaMaxG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) : ℝ := lambdaMax (aMatrix G alpha)

def vectorFor {V : Type*} [Fintype V] (M : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ M.mulVec x = t • x

noncomputable def joinQuotientMatrix (r1 r2 n1 n2 alpha : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = 0 then (if j = 0 then r1 + alpha * n2 else (1 - alpha) ^ 2 * n1 * n2)
    else (if j = 0 then 1 else r2 + alpha * n1)

noncomputable def neighborDegreeSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)

noncomputable def merrisRow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (u : V) : ℝ :=
  alpha * (G.degree u : ℝ) + (1 - alpha) * neighborDegreeSum G u / (G.degree u : ℝ)

-- Proposition 4.2 (join of two regular graphs).
def claim_12 : Prop :=
  ∀ (V W : Type*) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r s : ℕ),
    G.IsRegularOfDegree r → H.IsRegularOfDegree s →
    ∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ 1 →
      lambdaMaxG (G.sum H ⊔ completeBipartiteGraph V W) alpha =
        lambdaMax (joinQuotientMatrix (r : ℝ) (s : ℝ)
          (Fintype.card V : ℝ) (Fintype.card W : ℝ) alpha)

-- Proposition 4.4 (equivalent vertices have equal entries in a Perron vector).
def claim_14 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 → G.Connected →
    ∀ u v : V, (∃ e : G ≃g G, e u = v) →
      ∀ x : V → ℝ, vectorFor (aMatrix G alpha) (lambdaMaxG G alpha) x → x u = x v

-- Corollary 4.5 (eigenvectors are constant on equivalence classes).
def claim_15 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 → G.Connected →
    ∀ x : V → ℝ, vectorFor (aMatrix G alpha) (lambdaMaxG G alpha) x →
      ∀ u v : V, (∃ e : G ≃g G, e u = v) → x u = x v

-- Proposition 4.8 (Merris-type bounds).
def claim_18 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v : V, 0 < G.degree v) →
    ∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ 1 →
      lambdaMaxG G alpha ≤ Finset.univ.sup' Finset.univ_nonempty (fun v => merrisRow G alpha v) ∧
      Finset.univ.inf' Finset.univ_nonempty (fun v => merrisRow G alpha v) ≤ lambdaMaxG G alpha ∧
      (1 / 2 < alpha → alpha < 1 → G.Connected →
        (lambdaMaxG G alpha = Finset.univ.sup' Finset.univ_nonempty (fun v => merrisRow G alpha v) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d) ∧
        (lambdaMaxG G alpha = Finset.univ.inf' Finset.univ_nonempty (fun v => merrisRow G alpha v) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d))

end Audit.A7690
