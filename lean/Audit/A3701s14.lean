import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701s14

noncomputable def isIndep {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b

noncomputable def P {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I : Finset V,
    @ite _ (isIndep G I) (Classical.propDecidable _) (lam ^ (I.card : ℕ)) 0

noncomputable def Vert2 {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = 2)

noncomputable def Vertge3 {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) : Finset V :=
  Finset.univ.filter (fun v => 3 ≤ G.dist w v)

noncomputable def fRem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)).card

noncomputable def delSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ w ∧ ¬ G.Adj w v)

noncomputable def delN {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) : SimpleGraph {v : V // v ∈ delSet G w} :=
  G.induce (delSet G w)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    ∀ lam : ℝ, lam > 0 →
      ∀ w : V, (∀ v : V, G.degree v ≤ G.degree w) →
        lam * P (delN G w) lam
          = lam
              * (∏ v ∈ Vert2 G w,
                  (((fRem G w v + 1 : ℕ) : ℝ) * lam + 1)
                    ^ ((1 : ℝ) / ((fRem G w v + 1 : ℕ) : ℝ)))
              * (∏ v ∈ Vertge3 G w,
                  (((G.degree v + 1 : ℕ) : ℝ) * lam + 1)
                    ^ ((1 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ)))

end Audit.A3701s14
