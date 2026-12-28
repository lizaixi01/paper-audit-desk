import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s7

open scoped BigOperators

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def gradNorm {d : ℕ} (f : Vec d → ℝ) (w : Vec d) : ℝ :=
  ‖fderiv ℝ f w‖

noncomputable def localObjective {d : ℕ} (F : Vec d → ℝ) (μ : ℝ) (w w_t : Vec d) : ℝ :=
  F w + (μ / 2) * ‖w - w_t‖ ^ 2

noncomputable def Inexact {d : ℕ} (F : Vec d → ℝ) (μ : ℝ) (w_t w_star : Vec d) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧
    gradNorm (fun w => localObjective F μ w w_t) w_star ≤
      γ * gradNorm (fun w => localObjective F μ w w_t) w_t

noncomputable def aggregate {d N : ℕ} (K : ℕ) (S : Finset (Fin N)) (u : Fin N → Vec d) : Vec d :=
  (1 / (K : ℝ)) • (∑ k ∈ S, u k)

noncomputable def sgdSteps {d : ℕ} (η : ℝ) (gradSample : ℕ → Vec d → Vec d) : ℕ → Vec d → Vec d
  | 0, w => w
  | m + 1, w =>
      sgdSteps η (fun j => gradSample (j + 1)) m (w - η • (gradSample 0 w))

noncomputable def sgdEpochsUpdate {d : ℕ} (η : ℝ) (n E : ℕ)
    (gradSample : ℕ → Vec d → Vec d) (w : Vec d) : Vec d :=
  sgdSteps η gradSample (E * n) w

noncomputable def DeviceWeights (N : ℕ) (p : Fin N → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = 1

noncomputable def FedAvgRun (d N K T E : ℕ) (n : Fin N → ℕ) (η : ℝ) (w0 : Vec d)
    (S : Fin T → Finset (Fin N))
    (gradSample : Fin T → Fin N → ℕ → Vec d → Vec d)
    (w : ℕ → Vec d) : Prop :=
  w 0 = w0 ∧
  ∀ t : Fin T,
    (S t).card = K ∧
    w (t.val + 1) =
      aggregate K (S t) (fun k => sgdEpochsUpdate η (n k) E (gradSample t k) (w t.val))

noncomputable def FedProxRun (d N K T : ℕ) (F : Fin N → Vec d → ℝ) (μ : ℝ)
    (γ : Fin N → Fin T → ℝ)
    (solver : Fin T → Fin N → Vec d → Vec d)
    (w0 : Vec d) (S : Fin T → Finset (Fin N)) (w : ℕ → Vec d) : Prop :=
  w 0 = w0 ∧
  ∀ t : Fin T,
    (S t).card = K ∧
    (∀ k ∈ S t, Inexact (F k) μ (w t.val) (solver t k (w t.val)) (γ k t)) ∧
    w (t.val + 1) = aggregate K (S t) (fun k => solver t k (w t.val))

def claim_1 : Prop :=
  ∀ {d N K T E : ℕ} (p : Fin N → ℝ) (n : Fin N → ℕ)
    (η : ℝ) (w0 : Vec d) (S : Fin T → Finset (Fin N))
    (gradSample : Fin T → Fin N → ℕ → Vec d → Vec d)
    (F : Fin N → Vec d → ℝ) (w : ℕ → Vec d) (γ : ℝ),
    0 < K →
    K ≤ N →
    DeviceWeights N p →
    0 ≤ γ →
    γ ≤ 1 →
    FedAvgRun d N K T E n η w0 S gradSample w →
    (∀ t : Fin T, ∀ k ∈ S t,
      Inexact (F k) 0 (w t.val)
        (sgdEpochsUpdate η (n k) E (gradSample t k) (w t.val)) γ) →
    FedProxRun d N K T F 0 (fun _ _ => γ)
      (fun t k x => sgdEpochsUpdate η (n k) E (gradSample t k) x)
      w0 S w

end Audit.A3728s7
