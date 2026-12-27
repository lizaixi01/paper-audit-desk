import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2868s10

def Colors (c : ℕ) : Type :=
  {i : ℕ // 1 ≤ i ∧ i ≤ c}

def IsProperColoring {V : Type*} (G : SimpleGraph V) {c : ℕ} (Ψ : V → Colors c) : Prop :=
  ∀ g g' : V, G.Adj g g' → Ψ g ≠ Ψ g'

def TensorAdj {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) : Prop :=
  G.Adj x.1 y.1 ∧ H.Adj x.2 y.2

def IsProperTensorColoring {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) {c : ℕ}
    (Φ : V × W → Colors c) : Prop :=
  ∀ x y : V × W, TensorAdj G H x y → Φ x ≠ Φ y

def claim_1 : Prop :=
  ∀ (V W : Type*) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (c : ℕ) (Ψ : V → Colors c),
      IsProperColoring G Ψ →
        IsProperTensorColoring G H (fun p : V × W => Ψ p.1)

end Audit.A2868s10
