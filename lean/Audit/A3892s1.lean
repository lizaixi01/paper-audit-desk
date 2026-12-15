import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3892s1

noncomputable def packetLength (l : ℕ → ℝ) (k : ℕ) : ℝ := l k

noncomputable def arrivalTime (A : ℕ → ℝ) (k : ℕ) : ℝ := A k

noncomputable def serviceStart (Q : ℕ → ℝ) (k : ℕ) : ℝ := Q k

noncomputable def departureTime (c : ℝ) (Q l : ℕ → ℝ) (k : ℕ) : ℝ :=
  serviceStart Q k + packetLength l k / c

noncomputable def responseTime (c : ℝ) (A Q l : ℕ → ℝ) (k : ℕ) : ℝ :=
  departureTime c Q l k - arrivalTime A k

noncomputable def rateLatency (R T t : ℝ) : ℝ := max 0 (R * (t - T))

noncomputable def packetizedInput
    (A l : ℕ → ℝ) (I : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, I t = ∑' k : ℕ,
    if arrivalTime A k < t then packetLength l k else 0

noncomputable def packetizedOutput
    (c : ℝ) (Q l : ℕ → ℝ) (O : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, O t = ∑' k : ℕ,
    if departureTime c Q l k ≤ t then packetLength l k else 0

noncomputable def hasArrivalCurve
    (α : ℝ → ℝ) (I : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → I t - I s ≤ α (t - s)

noncomputable def offersServiceCurve
    (R T : ℝ) (I O : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∃ s : ℝ, s ∈ Set.Icc 0 t ∧
      O t ≥ I s + rateLatency R T (t - s)

noncomputable def fifoSystem
    (R T c : ℝ) (α : ℝ → ℝ) (I O : ℝ → ℝ)
    (A Q l : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < packetLength l k) ∧
  Monotone (arrivalTime A) ∧
  Monotone (serviceStart Q) ∧
  (∀ k : ℕ, departureTime c Q l k ≤ serviceStart Q (k + 1)) ∧
  packetizedInput A l I ∧
  packetizedOutput c Q l O ∧
  Monotone α ∧
  (∀ t : ℝ, 0 ≤ α t) ∧
  hasArrivalCurve α I ∧
  offersServiceCurve R T I O

noncomputable def networkCalculusBound (R T : ℝ) (α : ℝ → ℝ) : ℝ :=
  T + sSup {x : ℝ | ∃ t : ℝ, 0 ≤ t ∧ x = α t / R - t}

noncomputable def packetDelayBound (R T c l : ℝ) (α : ℝ → ℝ) : ℝ :=
  networkCalculusBound R T α - l * (1 / R - 1 / c)

noncomputable def claim_1 : Prop :=
  ∀ (R T c : ℝ) (α : ℝ → ℝ) (I O : ℝ → ℝ)
    (A Q l : ℕ → ℝ),
    0 < R →
    0 < c →
    0 ≤ T →
    R ≤ c →
    fifoSystem R T c α I O A Q l →
    ∀ n : ℕ,
      responseTime c A Q l n ≤
        packetDelayBound R T c (packetLength l n) α

end Audit.A3892s1
