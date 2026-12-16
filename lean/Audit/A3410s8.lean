import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s8

inductive Letter where
  | zero
  | one
  | two
  deriving DecidableEq

noncomputable def vertexZero : Fin 4 → ℝ := fun _ => 0

noncomputable def vertexOne : Fin 4 → ℝ := fun j => if j = 0 then 1 else 0

noncomputable def quadric (x y : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, (x j - y j) ^ 2

noncomputable def letterPropagator (a : Letter) (x : Fin 4 → ℝ) : ℝ :=
  match a with
  | Letter.zero => (quadric x vertexZero)⁻¹
  | Letter.one => (quadric x vertexOne)⁻¹
  | Letter.two => (quadric x vertexZero)⁻¹ * (quadric x vertexOne)⁻¹

noncomputable def chainPropagators (n : ℕ) (x : Fin n → (Fin 4 → ℝ)) : ℝ :=
  (((List.ofFn x).zip (List.ofFn x).tail).map (fun p => (quadric p.1 p.2)⁻¹)).prod

noncomputable def sequentialIntegrand (w : List Letter)
    (x : Fin w.length → (Fin 4 → ℝ)) : ℝ :=
  (Real.pi ^ (2 * w.length))⁻¹ *
    ((∏ i : Fin w.length, letterPropagator (w.get i) (x i)) *
      chainPropagators w.length x)

def sequentialPeriodWellDefined (w : List Letter) : Prop :=
  MeasureTheory.Integrable (sequentialIntegrand w) MeasureTheory.volume

def claim_1 : Prop :=
  ∀ w : List Letter, w ≠ [] →
    (sequentialPeriodWellDefined w ↔
      (w.head? = some Letter.two ∧ w.getLast? = some Letter.two))

end Audit.A3410s8
