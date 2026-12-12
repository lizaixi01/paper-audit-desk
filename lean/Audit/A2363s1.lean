import Mathlib

set_option autoImplicit false

namespace Audit.A2363s1

def completeBipartiteAdj (a b : ℕ) : Matrix (Sum (Fin a) (Fin b)) (Sum (Fin a) (Fin b)) ℝ :=
  fun x y => match x, y with
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
    | _, _ => 0

def completeBipartiteDegree (a b : ℕ) : Sum (Fin a) (Fin b) → ℝ :=
  fun x => match x with
    | Sum.inl _ => (b : ℝ)
    | Sum.inr _ => (a : ℝ)

def alphaMatrix {V : Type} [DecidableEq V] (alpha : ℝ)
    (adj : Matrix V V ℝ) (deg : V → ℝ) : Matrix V V ℝ :=
  fun i j => alpha * Matrix.diagonal deg i j + (1 - alpha) * adj i j

noncomputable def largestEigenvalue {V : Type} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ Matrix.mulVec M x = fun i => r * x i}

def claim_1 : Prop :=
  ∀ k : ℕ, 2 <= k →
    largestEigenvalue
      (alphaMatrix (1 / 2)
        (completeBipartiteAdj 1 (3 * k ^ 2 + 1))
        (completeBipartiteDegree 1 (3 * k ^ 2 + 1))) =
      (3 * (k : ℝ) ^ 2 + 1) / 2

end Audit.A2363s1
