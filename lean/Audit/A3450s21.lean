import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s21

open MeasureTheory

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (X Ω : Type) [Fintype X] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (κ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => X → ℝ) ℝ)
    (g : Fin m → Ω → X → ℝ),
    (∀ i x, Measurable (fun ω => g i ω x)) →
    (∀ i x, Integrable (fun ω => g i ω x) P) →
    (∫ ω, κ (fun i => g i ω) ∂P) = κ (fun i x => ∫ ω, g i ω x ∂P)

end Audit.A3450s21
