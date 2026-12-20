import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s6

open scoped BigOperators Classical
noncomputable def density {V : Type} (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  (((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card:ℝ)/((A.card:ℝ)*(B.card:ℝ))
def regular {V : Type} (G : SimpleGraph V) (η : ℝ) (A B : Finset V) : Prop :=
  0<η ∧ A.Nonempty ∧ B.Nonempty ∧
  ∀ X⊆A,∀ Y⊆B,η*(A.card:ℝ)≤X.card → η*(B.card:ℝ)≤Y.card →
    |density G X Y-density G A B|≤η
def claim_1 : Prop :=
  ∀ δ : ℝ,0<δ → ∀ k : ℕ,1≤k → ∃ η : ℝ,0<η ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : ℕ)
      (U : Fin k → Finset V) (W : Fin l → Finset V),
      (∀ i j,i<j → regular G η (U i) (U j) ∧ δ≤density G (U i) (U j)) →
      (∀ i j,regular G η (U i) (W j)) →
      ∃ x : Fin k → V,(∀ i,x i∈U i) ∧ (∀ i j,i≠j → G.Adj (x i) (x j)) ∧
        (∑ j,((∏ i,density G (U i) (W j))-δ)*(W j).card) ≤
          (((Finset.univ.biUnion W).filter (fun v => ∀ i,G.Adj (x i) v)).card:ℝ)

end Audit.A3465s6
