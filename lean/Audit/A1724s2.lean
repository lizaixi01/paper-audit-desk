import Mathlib

set_option autoImplicit false

namespace Audit.A1724s2

def IsCliqueFinset {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j

def CliqueNumberEq {V : Type} [Fintype V] (G : SimpleGraph V) (w : ℕ) : Prop :=
  (∃ S : Finset V, S.card = w ∧ IsCliqueFinset G S) ∧
  ∀ S : Finset V, IsCliqueFinset G S → S.card ≤ w

def signlessLaplacianMatrix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then (G.degree i : ℝ) else 0) + (if G.Adj i j then 1 else 0)

def HasSignlessLaplacianEigenvalue {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) : Prop :=
  ∃ v : V → ℝ, v ≠ 0 ∧ Matrix.mulVec (signlessLaplacianMatrix G) v = q • v

noncomputable def signlessLaplacianSpectralRadius {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {q : ℝ | HasSignlessLaplacianEigenvalue G q}

def IsKiteGraph {V : Type} [Fintype V] (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ C : Finset V, ∃ c0 : V, ∃ t : ℕ, ∃ path : ℕ → V,
    C.card = w ∧ c0 ∈ C ∧ t = Fintype.card V - w ∧
    (∀ k, k < t → path k ∉ C) ∧
    (∀ v, v ∉ C → ∃ k, k < t ∧ path k = v) ∧
    (∀ k l, k < t → l < t → path k = path l → k = l) ∧
    ∀ i j, G.Adj i j ↔
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨
      (∃ k, k + 1 < t ∧ ((path k = i ∧ path (k + 1) = j) ∨ (path k = j ∧ path (k + 1) = i))) ∨
      (0 < t ∧ ((c0 = i ∧ path 0 = j) ∨ (c0 = j ∧ path 0 = i)))

def claim_1 : Prop :=
  ∀ (n w : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → G.Connected → CliqueNumberEq G w → 3 ≤ w →
    signlessLaplacianSpectralRadius G ≥ (2 * (w : ℝ) - 1 + Real.sqrt (4 * (w : ℝ)^2 - 12 * (w : ℝ) + 17)) / 2 ∧
    (signlessLaplacianSpectralRadius G = (2 * (w : ℝ) - 1 + Real.sqrt (4 * (w : ℝ)^2 - 12 * (w : ℝ) + 17)) / 2 ↔ IsKiteGraph G (n - 1) ∧ w = n - 1)

end Audit.A1724s2
