import Mathlib

set_option autoImplicit false

namespace Audit.A1724s1

def isBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ i j, G.Adj i j → c i ≠ c j

def isCompleteBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool,
    (∃ i, c i = true) ∧
    (∃ i, c i = false) ∧
    ∀ i j, G.Adj i j ↔ c i ≠ c j

def cliqueNumberEqTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ i j, i ≠ j ∧ G.Adj i j) ∧
  ¬ ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k

noncomputable def signlessLaplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j =>
    (if i = j then ∑ u, if G.Adj i u then (1 : ℝ) else 0 else 0) +
    (if G.Adj i j then (1 : ℝ) else 0)

noncomputable def signlessLaplacianSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ Matrix.mulVec (signlessLaplacianMatrix G) v = x • v}

noncomputable def theoremBoundCaseOne (n : ℕ) : ℝ :=
  let k : ℝ := ((n / 2 : ℕ) : ℝ)
  let r : ℝ := ((n % 2 : ℕ) : ℝ)
  ((3 * (2 : ℝ) - 4) * k + 3 * r - 2 +
    Real.sqrt (k ^ 2 * (2 : ℝ) ^ 2 + ((2 * r + 4) * (2 : ℝ) - 8 * r) * k + (r - 2) ^ 2)) / 2

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    cliqueNumberEqTwo G →
    isBipartiteGraph G ∧
    signlessLaplacianSpectralRadius G ≤ (n : ℝ) ∧
    (signlessLaplacianSpectralRadius G = (n : ℝ) ↔ isCompleteBipartiteGraph G) ∧
    signlessLaplacianSpectralRadius G ≤ theoremBoundCaseOne n ∧
    (signlessLaplacianSpectralRadius G = theoremBoundCaseOne n ↔ isCompleteBipartiteGraph G)

end Audit.A1724s1
