import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7552

open Set Filter Topology MeasureTheory

abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Evolution (n : ℕ) := State n → ℝ → State n

-- The field may be discontinuous. Null sets are for Lebesgue measure in state space.
def filippov {n : ℕ} (f : State n → State n) (x v : State n) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ N : Set (State n), volume N = 0 →
    v ∈ closure (convexHull ℝ (f '' (Metric.ball x r \ N)))

def trajectory {n : ℕ} (f : ℝ → State n → State n) (x : State n) (u : ℝ → State n) : Prop :=
  u 0 = x ∧ (∀ b : ℝ, 0 < b → AbsolutelyContinuousOnInterval u 0 b) ∧
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ v, HasDerivAt u v t ∧ filippov (f t) (u t) v

def solves {n : ℕ} (f : ℝ → State n → State n) (φ : Evolution n) : Prop :=
  ∀ x, trajectory f x (φ x) ∧ ∀ u, trajectory f x u → EqOn u (φ x) (Ici 0)

def autonomous {n : ℕ} (φ : Evolution n) : Prop :=
  ∃ f : State n → State n, solves (fun _ => f) φ ∧ (∀ x, filippov f x 0 ↔ x = 0)

def stableZero {n : ℕ} (φ : Evolution n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x, ‖x‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖φ x t‖ < ε

def settledBy {n : ℕ} (φ : Evolution n) (T : ℝ) : Prop :=
  ∀ x, ∀ t ≥ T, φ x t = 0

noncomputable def settling {n : ℕ} (φ : Evolution n) (x : State n) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ∀ t ≥ s, φ x t = 0}

def preset {n : ℕ} {P : Type} (φ : P → Evolution n) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ ρ, stableZero (φ ρ) ∧ settledBy (φ ρ) T

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ φ : Evolution n, autonomous φ → ¬ preset (fun _ : Unit => φ)

def classOne (κ : ℝ → ℝ) : Prop :=
  ContinuousOn κ (Ici 0) ∧ StrictMonoOn κ (Ici 0) ∧ κ 0 = 0 ∧
    MapsTo κ (Ici 0) (Ico 0 1) ∧ Tendsto κ atTop (𝓝 1)

def classInf (a : ℝ → ℝ) : Prop :=
  ContinuousOn a (Ici 0) ∧ StrictMonoOn a (Ici 0) ∧ a 0 = 0 ∧
    MapsTo a (Ici 0) (Ici 0) ∧ Tendsto a atTop atTop

def claim_2 : Prop :=
  ∀ κ, classOne κ → BijOn κ (Ici 0) (Ico 0 1)

def claim_3 : Prop :=
  ∀ κ, classOne κ →
    let g := Function.invFunOn κ (Ici 0)
    g 0 = 0 ∧ ContinuousOn g (Ico 0 1) ∧ StrictMonoOn g (Ico 0 1) ∧
      Tendsto g (𝓝[<] 1) atTop

def claim_4 : Prop :=
  ∀ a k₁ k₂, classInf a → classOne k₁ → classOne k₂ →
    classOne (k₁ ∘ a) ∧ classInf ((Function.invFunOn k₁ (Ici 0)) ∘ k₂)

def potential {n : ℕ} (V : State n → ℝ) : Prop :=
  Continuous V ∧ V 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < V x) ∧
    ∀ b : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → b ≤ V x

-- Pointwise time derivative along trajectories where the hypothesis is imposed.
def decay {n : ℕ} (φ : Evolution n) (κ : ℝ → ℝ) (V : State n → ℝ)
    (T p : ℝ) (region : State n → Prop) (cmp : ℝ → ℝ → Prop) : Prop :=
  ∀ x, ∀ t : ℝ, 0 < t → region (φ x t) →
    let v := V (φ x t)
    deriv κ v ≠ 0 ∧ ∃ d : ℝ, HasDerivAt (V ∘ φ x) d t ∧
      cmp d (-(1 / ((1-p)*T)) * (κ v ^ p / deriv κ v))

def claim_5 : Prop :=
  ∀ (n l : ℕ), 0 < n → ∀ (φ : State l → Evolution n) (κ : ℝ → ℝ) (V : State n → ℝ),
    (∀ ρ, autonomous (φ ρ)) → classOne κ → (∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r) →
    potential V →
    (∀ T : ℝ, 0 < T → ∃ (ρ : State l) (p : ℝ), 0 ≤ p ∧ p < 1 ∧
      decay (φ ρ) κ V T p (fun x => x ≠ 0) (· ≤ ·)) →
    preset φ ∧ ∀ (T : ℝ) (ρ : State l) (p : ℝ), 0 < T → 0 ≤ p → p < 1 →
      decay (φ ρ) κ V T p (fun x => x ≠ 0) Eq →
      settledBy (φ ρ) T ∧ IsLUB (range (settling (φ ρ))) T

def boundedBy {n : ℕ} (φ : Evolution n) (T b : ℝ) : Prop :=
  ∀ x, ∀ t ≥ T, ‖φ x t‖ ≤ b

def claim_6 : Prop :=
  ∀ (n l : ℕ), 0 < n → ∀ (φ : State l → Evolution n) (κ : ℝ → ℝ) (V : State n → ℝ),
    (∀ ρ, autonomous (φ ρ)) → classOne κ → (∀ r : ℝ, 0 < r → DifferentiableAt ℝ κ r) →
    potential V →
    (∀ T μ : ℝ, 0 < T → 0 < μ → ∃ (ρ : State l) (p : ℝ), 0 ≤ p ∧ p < 1 ∧
      decay (φ ρ) κ V T p (fun x => μ ≤ ‖x‖) (· ≤ ·)) →
    (∀ (T μ : ℝ) (ρ : State l) (p : ℝ), 0 < T → 0 < μ → 0 ≤ p → p < 1 →
      decay (φ ρ) κ V T p (fun x => μ ≤ ‖x‖) (· ≤ ·) →
      (∀ a b, classInf a → classInf b → (∀ x, a ‖x‖ ≤ V x ∧ V x ≤ b ‖x‖) →
        boundedBy (φ ρ) T (Function.invFunOn a (Ici 0) (b μ))) ∧
      (∀ a, classInf a → (∀ x, V x = a ‖x‖) → boundedBy (φ ρ) T μ)) ∧
    (∀ T b : ℝ, 0 < T → 0 < b → ∃ ρ, boundedBy (φ ρ) T b)

-- d is the reciprocal of the positive derivative, with value zero for an infinite derivative.
def reciprocalSlope (κ d : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r →
    (∃ a : ℝ, 0 < a ∧ HasDerivWithinAt κ a (Ici 0) r ∧ d r = a⁻¹) ∨
    (Tendsto (slope κ r) (𝓝[Ici 0 \ {r}] r) atTop ∧ d r = 0)

noncomputable def feedback {m : ℕ} (κ d : ℝ → ℝ) (T p g η : ℝ) (x : State m) : State m :=
  if x = 0 then 0 else
    (-(1 / ((1-p)*T)) * (κ ‖x‖ ^ p) * d ‖x‖ / ‖x‖) • x -
    (g / (‖x‖ + η)) • x

def claim_7 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (κ d : ℝ → ℝ) (δ p g : ℝ) (Δ : ℝ → State m → State m),
    classOne κ → reciprocalSlope κ d → 0 ≤ δ → 0 ≤ p → p < 1 → δ < g →
    (∀ t ≥ 0, ∀ x, ‖Δ t x‖ ≤ δ) →
    ∀ φ : ℝ → ℝ → Evolution m,
      (∀ T > 0, ∀ η ≥ 0, solves (fun t x => feedback κ d T p g η x + Δ t x) (φ T η)) →
      (∀ T > 0, ∀ η ≥ 0, boundedBy (φ T η) T (δ * η / (g - δ))) ∧
      (∀ T > 0, ∀ b > 0, ∃ η ≥ 0, boundedBy (φ T η) T b) ∧
      (∀ T > 0, stableZero (φ T 0) ∧ settledBy (φ T 0) T)

end Audit.A7552
