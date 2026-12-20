import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s4

noncomputable def aAlphaMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) : Matrix V V ℝ := by
  classical
  exact fun i j => if i = j then α * (G.degree i : ℝ)
    else if G.Adj i j then 1 - α else 0

def IsEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : ℝ) : Prop :=
  ∃ v : V → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v

def IsLeastEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (μ : ℝ) : Prop :=
  IsEigenvalue M μ ∧ ∀ ν : ℝ, IsEigenvalue M ν → μ ≤ ν

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V),
    T.IsTree → 2 ≤ Fintype.card V →
    ∀ α : ℝ, (1 / 2 : ℝ) < α → α < 1 →
      ∀ μ : ℝ, IsLeastEigenvalue (aAlphaMatrix T α) μ →
        2 * α - 1 ≤ μ ∧
          (μ = 2 * α - 1 ↔ Nonempty (T ≃g (⊤ : SimpleGraph (Fin 2))))

end Audit.A8889s4
