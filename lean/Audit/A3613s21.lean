import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s21

open Finset
open Classical

def graphSymmetric (V : Type*) (adj : V → V → Prop) : Prop :=
  ∀ u v, adj u v → adj v u

def graphLoopless (V : Type*) (adj : V → V → Prop) : Prop :=
  ∀ v, ¬ adj v v

noncomputable def graphDegree (V : Type*) [Fintype V] (adj : V → V → Prop) (v : V) : ℕ :=
  (univ.filter (fun w => adj v w)).card

def graphRegular (V : Type*) [Fintype V] (adj : V → V → Prop) (d : ℕ) : Prop :=
  ∀ v, graphDegree V adj v = d

noncomputable def kddAdj (d : ℕ) : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → Prop :=
  fun a b => match a, b with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False

noncomputable def graphHoms (V W : Type*) [Fintype V] [DecidableEq V] [Fintype W]
    (adjG : V → V → Prop) (adjH : W → W → Prop) : Finset (V → W) :=
  univ.filter (fun f => ∀ u v, adjG u v → adjH (f u) (f v))

noncomputable def homWeight (V W : Type*) [Fintype V] (lam : W → ℝ) (f : V → W) : ℝ :=
  ∏ v : V, lam (f v)

noncomputable def partitionZ (V W : Type*) [Fintype V] [DecidableEq V] [Fintype W]
    (adjG : V → V → Prop) (adjH : W → W → Prop) (lam : W → ℝ) : ℝ :=
  ∑ f ∈ graphHoms V W adjG adjH, homWeight V W lam f

def claim_1 : Prop :=
  ∀ (d N : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (adjG : V → V → Prop)
    (_ : graphSymmetric V adjG) (_ : graphLoopless V adjG)
    (_ : Fintype.card V = N) (_ : graphRegular V adjG d)
    (W : Type*) [Fintype W] (adjH : W → W → Prop)
    (_ : graphSymmetric W adjH) (lam : W → ℝ) (_ : ∀ i, 0 < lam i),
    partitionZ V W adjG adjH lam ≤
      (partitionZ (Fin d ⊕ Fin d) W (kddAdj d) adjH lam) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s21
