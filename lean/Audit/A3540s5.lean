import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s5

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology

noncomputable def dotp {d : ℕ} (v w : Fin d → ℝ) : ℝ :=
  ∑ i, v i * w i

noncomputable def zstar {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  ⨅ w : {w // w ∈ S}, dotp c w.1

def Wstar {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ dotp c w = zstar S c}

noncomputable def ellT {d : ℕ} (S : Set (Fin d → ℝ)) (chat c : Fin d → ℝ) : ℝ :=
  (⨆ w : {w // w ∈ Wstar S chat}, dotp c w.1) - zstar S c

noncomputable def ellS {d : ℕ} (S : Set (Fin d → ℝ)) (oracle : (Fin d → ℝ) → Fin d → ℝ) (chat c : Fin d → ℝ) : ℝ :=
  (⨆ w : {w // w ∈ S}, dotp (c - 2 • chat) w.1) + 2 * dotp chat (oracle c) - zstar S c

noncomputable def condMean {d : ℕ} {X : Type*} [MeasurableSpace X] (κ : Kernel X (Fin d → ℝ)) (x : X) : Fin d → ℝ :=
  ∫ c, c ∂(κ x)

noncomputable def riskT {d : ℕ} {X : Type*} [MeasurableSpace X] (S : Set (Fin d → ℝ)) (μX : Measure X) (κ : Kernel X (Fin d → ℝ)) (f : X → Fin d → ℝ) : ℝ :=
  ∫ x, (∫ c, ellT S (f x) c ∂(κ x)) ∂μX

noncomputable def riskS {d : ℕ} {X : Type*} [MeasurableSpace X] (S : Set (Fin d → ℝ)) (oracle : (Fin d → ℝ) → Fin d → ℝ) (μX : Measure X) (κ : Kernel X (Fin d → ℝ)) (f : X → Fin d → ℝ) : ℝ :=
  ∫ x, (∫ c, ellS S oracle (f x) c ∂(κ x)) ∂μX

def claim_1 : Prop :=
  ∀ {d : ℕ} {X : Type*} [MeasurableSpace X] (μX : Measure X) [IsProbabilityMeasure μX]
    (κ : Kernel X (Fin d → ℝ)) [IsMarkovKernel κ]
    (S : Set (Fin d → ℝ)) (oracle : (Fin d → ℝ) → Fin d → ℝ),
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ c, oracle c ∈ Wstar S c) →
    (∀ x, Integrable id (κ x)) →
    Integrable (condMean κ) μX →
    (∀ᵐ x ∂μX, ∃! w, w ∈ Wstar S (condMean κ x)) →
    (∀ x, (κ x).map (fun c => 2 • condMean κ x - c) = κ x) →
    (∀ x, (κ x).AbsolutelyContinuous volume) →
    (interior S).Nonempty →
    ∀ f : X → Fin d → ℝ, Measurable f →
    (∀ g : X → Fin d → ℝ, Measurable g → riskS S oracle μX κ f ≤ riskS S oracle μX κ g) →
    (∀ᵐ x ∂μX, f x = condMean κ x) ∧
    (∀ g : X → Fin d → ℝ, Measurable g → riskT S μX κ f ≤ riskT S μX κ g)

end Audit.A3540s5
