import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s8

def isRNet {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.edist v u ≤ (r : ℕ∞)

noncomputable def lam1 {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  sSup (spectrum ℝ (G.adjMatrix ℝ))

def claim_1 : Prop :=
  ∀ (r : ℕ), 0 < r →
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W), Nonempty W →
    ∀ (S : Set V), isRNet G r S →
    ∀ (f : W → V), Function.Injective f →
      (∀ a b : W, H.Adj a b ↔ G.Adj (f a) (f b)) →
      (∀ v : V, (∃ w : W, f w = v) ↔ v ∉ S) →
      (lam1 H) ^ (2 * r) ≤ (lam1 G) ^ (2 * r) - 1

end Audit.A3522s8
