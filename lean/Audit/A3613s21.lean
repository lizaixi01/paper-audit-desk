import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s21

open Classical

noncomputable def isGraphHom {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (f v)

open Classical in
noncomputable def Z {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (lam : W → ℝ) : ℝ :=
  ∑ f : V → W, if isGraphHom G H f then ∏ v, lam (f v) else 0

noncomputable def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  ⊤ \ ((⊤ : SimpleGraph (Fin d)).map Function.Embedding.inl ⊔
        (⊤ : SimpleGraph (Fin d)).map Function.Embedding.inr)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N d : ℕ),
    Fintype.card V = N →
    (∀ v, G.degree v = d) →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) (lam : W → ℝ),
      (∀ w, 0 < lam w) →
      Z G H lam ≤ (Z (Kdd d) H lam) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s21
