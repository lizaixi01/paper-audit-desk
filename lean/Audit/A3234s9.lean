import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s9

def IsInd {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v

noncomputable def indSets {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun I => IsInd G I) (Classical.decPred _) Finset.univ

def IsMatch {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ S, ∃ a b, a ≠ b ∧ G.Adj a b ∧ e = s(a, b)) ∧
  (∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∀ a, a ∈ e → a ∉ f)

noncomputable def matchSets {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V)) (fun S => IsMatch G S) (Classical.decPred _) Finset.univ

noncomputable def indepPoly {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ indSets G, lam ^ I.card

noncomputable def matchPoly {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ S ∈ matchSets G, lam ^ S.card

noncomputable def ik {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  ((indSets G).filter (fun I => I.card = k)).card

noncomputable def mk {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  ((matchSets G).filter (fun S => S.card = k)).card

noncomputable def probIndSize {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (lam : ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ (indSets G).filter (fun I => I.card = k), lam ^ I.card / indepPoly G lam

noncomputable def probMatchSize {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (lam : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (matchSets G).filter (fun S => S.card = k), lam ^ S.card / matchPoly G lam

noncomputable def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun x y => (∃ a b, x = Sum.inl a ∧ y = Sum.inr b) ∨ (∃ a b, x = Sum.inr a ∧ y = Sum.inl b))

noncomputable def Hdn (d n : ℕ) : SimpleGraph (Fin (n / (2 * d)) × (Fin d ⊕ Fin d)) :=
  SimpleGraph.fromRel (fun x y => x.1 = y.1 ∧ (Kdd d).Adj x.2 y.2)

def claim_1 : Prop :=
  ∀ d n : ℕ, 2 * d ∣ n → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) / 2 →
    (∃ lam : ℝ, 0 < lam ∧
      ik (Hdn d n) k * lam ^ k / indepPoly (Hdn d n) lam = probIndSize (Hdn d n) lam k ∧
      1 / (2 * Real.sqrt (n : ℝ)) < probIndSize (Hdn d n) lam k) ∧
    (∃ lam : ℝ, 0 < lam ∧
      mk (Hdn d n) k * lam ^ k / matchPoly (Hdn d n) lam = probMatchSize (Hdn d n) lam k ∧
      1 / (2 * Real.sqrt (n : ℝ)) < probMatchSize (Hdn d n) lam k)

end Audit.A3234s9
