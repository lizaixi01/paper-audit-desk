import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s11

open Classical

structure BHyp (V : Type) where
  edgeSet : Set (Finset V)
  relSet : Set (Finset V × Finset V)
  rel_symm : ∀ A B, (A, B) ∈ relSet → (B, A) ∈ relSet

noncomputable def frameGraph {V : Type} [DecidableEq V] (M : BHyp V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => ({a, b} : Finset V) ∈ M.edgeSet)

def indFun {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def tFun {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  indFun (A ∪ B) - indFun A - indFun B + indFun (A ∩ B)

noncomputable def wSpace {V : Type} [Fintype V] [DecidableEq V] (M : BHyp V) :
    Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {f | ∃ A B, (A, B) ∈ M.relSet ∧ f = tFun A B}

def inCone {V : Type} [Fintype V] [DecidableEq V]
    (gens : Set (Finset V → ℝ)) (f : Finset V → ℝ) : Prop :=
  ∃ s : Finset (Finset V → ℝ), ∃ c : (Finset V → ℝ) → ℝ,
    (∀ g ∈ s, g ∈ gens ∧ 0 ≤ c g) ∧ f = ∑ g ∈ s, c g • g

def inQ {V : Type} [Fintype V] [DecidableEq V] (f : Finset V → ℝ) : Prop :=
  ∃ a : ℝ, ∃ q : Finset V → ℝ,
    inCone {g | (∃ A B, g = tFun A B) ∨ ∃ A, g = indFun A} q ∧
    f = a • indFun (∅ : Finset V) + q

noncomputable def hFun {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) : Finset V → ℝ :=
  -indFun X
    + (∑ S ∈ Finset.univ.filter (fun S : Finset V =>
        ∃ u, u ∈ X ∧ ∃ v, v ∈ X ∧ u ≠ v ∧ S = ({u, v} : Finset V) ∧ H.Adj u v), indFun S)
    - ∑ v ∈ X, (((Finset.univ.filter (fun w => w ∈ X ∧ H.Adj w v)).card : ℝ) - 1) • indFun ({v} : Finset V)

def IsThick {V : Type} [Fintype V] [DecidableEq V] (M : BHyp V) : Prop :=
  ∃ w ∈ wSpace M, ∃ q : Finset V → ℝ,
    inQ q ∧ hFun (frameGraph M) (Finset.univ : Finset V) = w + q

def IsForest {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v (p : G.Walk v v), ¬ p.IsCycle

def claim_1 : Prop :=
  ∀ (V1 V2 F V : Type) (inst1 : Fintype V1) (inst2 : Fintype V2) (inst3 : Fintype V)
    (inst4 : DecidableEq V1) (inst5 : DecidableEq V2) (inst6 : DecidableEq V),
    ∀ (M1 : BHyp V1) (M2 : BHyp V2) (φ1 : F → V1) (φ2 : F → V2)
      (τ1 : V1 → V) (τ2 : V2 → V) (M : BHyp V),
      Function.Injective φ1 → Function.Injective φ2 →
      Function.Injective τ1 → Function.Injective τ2 →
      (∀ v1 v2, τ1 v1 = τ2 v2 ↔ ∃ f, φ1 f = v1 ∧ φ2 f = v2) →
      (∀ v, (∃ v1, τ1 v1 = v) ∨ ∃ v2, τ2 v2 = v) →
      M.edgeSet =
        {S | (∃ K, K ∈ M1.edgeSet ∧ S = Finset.image τ1 K) ∨
             (∃ K, K ∈ M2.edgeSet ∧ S = Finset.image τ2 K)} ∪
        {S | ∃ K1 K2, K1 ∈ M1.edgeSet ∧ K2 ∈ M2.edgeSet ∧
             (∀ f, φ1 f ∈ K1) ∧ (∀ f, φ2 f ∈ K2) ∧
             S = Finset.image τ1 K1 ∪ Finset.image τ2 K2} →
      M.relSet =
        {p | (∃ A B, (A, B) ∈ M1.relSet ∧
              p = (Finset.image τ1 A, Finset.image τ1 B)) ∨
             (∃ A B, (A, B) ∈ M2.relSet ∧
              p = (Finset.image τ2 A, Finset.image τ2 B))} ∪
        {p | ∃ K1 K2, K1 ∈ M1.edgeSet ∧ K2 ∈ M2.edgeSet ∧
             (∀ f, φ1 f ∈ K1) ∧ (∀ f, φ2 f ∈ K2) ∧
             p = (Finset.image τ1 K1, Finset.image τ2 K2)} →
      IsThick M1 → IsThick M2 →
      (∀ f g, (frameGraph M1).Adj (φ1 f) (φ1 g) ↔ (frameGraph M2).Adj (φ2 f) (φ2 g)) →
      IsForest ((frameGraph M1).induce (Set.range φ1)) →
      IsThick M

end Audit.A3076s11
