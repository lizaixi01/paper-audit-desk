import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s6

def IsCliqueFinset {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

noncomputable def omegaNat {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset V => IsCliqueFinset G s)).sup Finset.card

def HFree {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ ∃ f : W → V, Function.Injective f ∧ ∀ u v, H.Adj u v ↔ G.Adj (f u) (f v)

def Anticomplete {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

noncomputable def claim_1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        HFree G H →
        (omegaNat G : ℝ) < (Fintype.card V : ℝ) ^ δ →
          ∃ A B : Finset V,
            Disjoint A B ∧
            (Fintype.card V : ℝ) ^ δ ≤ (A.card : ℝ) ∧
            (Fintype.card V : ℝ) ^ δ ≤ (B.card : ℝ) ∧
            Anticomplete G A B

end Audit.A3054s6
