import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s4

noncomputable def graphPerfect {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ W : Finset V, (G.induce (W : Set V)).chromaticNumber = (G.induce (W : Set V)).cliqueNum

noncomputable def graphGood {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : Prop :=
  (∀ v, 0 ≤ f v ∧ f v ≤ 1) ∧
  ∀ P : Finset V, graphPerfect (G.induce (P : Set V)) → ∑ v ∈ P, f v ≤ 1

noncomputable def graphNarrow {V : Type} [Fintype V] (G : SimpleGraph V) (α : ℝ) : Prop :=
  ∀ f : V → ℝ, graphGood G f → ∑ v : V, Real.rpow (f v) α ≤ 1

noncomputable def obtainedBySubstitution {A B C : Type} (H1 : SimpleGraph A) (H2 : SimpleGraph B)
    (H : SimpleGraph C) : Prop :=
  ∃ (v : A) (e : C ≃ {x : A ⊕ B // x ≠ Sum.inl v}),
    (∀ x y : C, H.Adj x y ↔
      (match (e x).val, (e y).val with
        | Sum.inl a, Sum.inl b => H1.Adj a b
        | Sum.inr a, Sum.inr b => H2.Adj a b
        | Sum.inl a, Sum.inr _ => H1.Adj a v
        | Sum.inr _, Sum.inl b => H1.Adj v b)) ∧
    (∀ a b : B, H.Adj (e.symm ⟨Sum.inr a, by simp⟩) (e.symm ⟨Sum.inr b, by simp⟩) ↔ H2.Adj a b) ∧
    (∀ a b : A, ∀ ha : a ≠ v, ∀ hb : b ≠ v,
      H.Adj (e.symm ⟨Sum.inl a, fun h => ha (Sum.inl.inj h)⟩)
            (e.symm ⟨Sum.inl b, fun h => hb (Sum.inl.inj h)⟩) ↔ H1.Adj a b) ∧
    (∀ a : A, ∀ ha : a ≠ v, ∀ b : B,
      H.Adj (e.symm ⟨Sum.inl a, fun h => ha (Sum.inl.inj h)⟩)
            (e.symm ⟨Sum.inr b, by simp⟩) ↔ H1.Adj a v)

def claim_1 : Prop :=
  ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    (H1 : SimpleGraph A) (H2 : SimpleGraph B) (H : SimpleGraph C) (α : ℝ),
    1 ≤ α → 2 ≤ Fintype.card A → 2 ≤ Fintype.card B →
    graphNarrow H1 α → graphNarrow H2 α → obtainedBySubstitution H1 H2 H →
    graphNarrow H α

end Audit.A3054s4
