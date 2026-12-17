import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s65

open Finset SimpleGraph
open scoped Classical

abbrev Law := {r : ℕ →₀ ℚ // ∀ i, 0 ≤ r i}

def completeBetween (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj i j := match i, j with
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | _, _ => False
  symm := by constructor; intro i j; cases i <;> cases j <;> exact id
  loopless := by constructor; intro i; cases i <;> exact id

noncomputable def independenceValue {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : ℝ) : ℝ :=
  ∑ s ∈ univ.powerset.filter (fun s => ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v), z ^ s.card

noncomputable def observedValues (ρ : Law) (z : ℝ) : Set ℝ :=
  {x | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
    0 < Fintype.card V ∧
    (∀ d : ℕ, ((univ.filter (fun u : V =>
      (univ.filter (fun v => G.Adj u v)).card = d)).card : ℝ) = Fintype.card V * (ρ.val d : ℝ)) ∧
    independenceValue G z ^ (1 / (Fintype.card V : ℝ)) = x}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ z : ℝ, 0 < z → ∃ F : Law → ℝ,
    (∀ r : Law, (∀ i ∈ r.val.support, i = 0) → F r = (2 : ℝ) ^ (r.val 0 : ℝ)) ∧
    (∀ (r : Law) (a b : ℕ), IsLeast (r.val.support.erase 0 : Set ℕ) a →
      IsGreatest (r.val.support.erase 0 : Set ℕ) b →
      let Q := independenceValue (completeBetween a b) z
      (((a : ℚ) * r.val a ≤ (b : ℚ) * r.val b) →
        ∃ s : Law, s.val = r.val - Finsupp.single a (r.val a) - Finsupp.single b ((a : ℚ) / b * r.val a)
        ∧ F r = Q ^ ((r.val a : ℝ) / b) * F s) ∧
      (((b : ℚ) * r.val b ≤ (a : ℚ) * r.val a) →
        ∃ s : Law, s.val = r.val - Finsupp.single a ((b : ℚ) / a * r.val b) - Finsupp.single b (r.val b)
        ∧ F r = Q ^ ((r.val b : ℝ) / a) * F s)) ∧
    ∀ r : Law, (∑ i ∈ r.val.support, r.val i) = 1 → IsGreatest (observedValues r z) (F r)

end Audit.A3789s65
