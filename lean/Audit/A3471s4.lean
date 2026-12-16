import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s4

open MeasureTheory Set Filter

noncomputable def paperSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

noncomputable def labelReal (y : Bool) : ℝ := if y then 1 else -1

noncomputable def paperBall {d : ℕ} (X : Set (Fin d → ℝ)) (N : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (ε : ℝ) : Set (Fin d → ℝ) :=
  {x' | x' ∈ X ∧ N (x' - x) ≤ ε}

noncomputable def paperDB {d : ℕ} (X : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    Set (Fin d → ℝ) :=
  {x | x ∈ X ∧ f x = 0}

noncomputable def paperBdyBall {d : ℕ} (X : Set (Fin d → ℝ)) (N : (Fin d → ℝ) → ℝ)
    (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ X ∧ ∃ x' ∈ paperBall X N x ε, f x * f x' ≤ 0}

noncomputable def robustError {d : ℕ} (X : Set (Fin d → ℝ)) (N : (Fin d → ℝ) → ℝ)
    (D : Measure (↥X × Bool)) (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  (D {z : ↥X × Bool |
      ∃ x' ∈ paperBall X N (z.1 : Fin d → ℝ) ε,
        f x' * labelReal z.2 ≤ 0}).toReal

noncomputable def naturalError {d : ℕ} (X : Set (Fin d → ℝ))
    (D : Measure (↥X × Bool)) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (D {z : ↥X × Bool |
      f (z.1 : Fin d → ℝ) * labelReal z.2 ≤ 0}).toReal

noncomputable def boundaryError {d : ℕ} (X : Set (Fin d → ℝ)) (N : (Fin d → ℝ) → ℝ)
    (D : Measure (↥X × Bool)) (f : (Fin d → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  (D {z : ↥X × Bool |
      (z.1 : Fin d → ℝ) ∈ paperBdyBall X N f ε ∧
        0 < f (z.1 : Fin d → ℝ) * labelReal z.2}).toReal

noncomputable def conditionalRisk (φ : ℝ → ℝ) (η α : ℝ) : ℝ :=
  η * φ α + (1 - η) * φ (-α)

noncomputable def paperH (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf (Set.range (conditionalRisk φ η))

noncomputable def paperHminus (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf {r | ∃ α : ℝ, α * (2 * η - 1) ≤ 0 ∧ r = conditionalRisk φ η α}

noncomputable def classificationCalibrated (φ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, η ∈ Set.Icc 0 1 → η ≠ 1 / 2 → paperHminus φ η > paperH φ η

noncomputable def tildePsi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  paperHminus φ ((1 + θ) / 2) - paperH φ ((1 + θ) / 2)

noncomputable def paperConj (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup ((fun u : ℝ => u * v - g u) '' Set.Icc 0 1)

noncomputable def paperBiconj (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sSup ((fun v : ℝ => θ * v - paperConj g v) '' Set.univ)

noncomputable def paperPsi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  paperBiconj (tildePsi φ) θ

noncomputable def surrogateRisk {d : ℕ} (X : Set (Fin d → ℝ))
    (D : Measure (↥X × Bool)) (φ : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ z : ↥X × Bool, φ (f (z.1 : Fin d → ℝ) * labelReal z.2) ∂D

noncomputable def worstSurrogate {d : ℕ} (X : Set (Fin d → ℝ)) (N : (Fin d → ℝ) → ℝ)
    (D : Measure (↥X × Bool)) (φ : ℝ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (lam ε : ℝ) : ℝ :=
  ∫ z : ↥X × Bool,
    sSup ((fun x' : Fin d → ℝ => φ (f x' * f (z.1 : Fin d → ℝ) / lam))
      '' paperBall X N (z.1 : Fin d → ℝ) ε) ∂D

noncomputable def IsPaperNorm {d : ℕ} (N : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x : Fin d → ℝ, 0 ≤ N x) ∧
  (∀ x : Fin d → ℝ, N x = 0 ↔ x = 0) ∧
  (∀ x y : Fin d → ℝ, N (x + y) ≤ N x + N y) ∧
  (∀ (c : ℝ) (x : Fin d → ℝ), N (c • x) = |c| * N x)

def claim_1 : Prop :=
  ∀ (d : ℕ) (X : Set (Fin d → ℝ)) (N : (Fin d → ℝ) → ℝ),
    IsPaperNorm N →
    2 ≤ Nat.card ↥X →
    ∀ (φ : ℝ → ℝ), classificationCalibrated φ →
    (∀ x : ℝ, 0 ≤ φ x) →
    Tendsto φ atTop (nhds 0) →
    ∀ (ξ θ ε : ℝ), 0 < ξ → θ ∈ Set.Icc 0 1 → 0 < ε →
    ∃ (D : Measure (↥X × Bool)) (_ : IsProbabilityMeasure D)
      (f : (Fin d → ℝ) → ℝ) (lam : ℝ),
      0 < lam ∧
      robustError X N D f ε -
          sInf (Set.range (fun g : (Fin d → ℝ) → ℝ => naturalError X D g)) = θ ∧
      paperPsi φ (θ - worstSurrogate X N D φ f lam ε) ≤
          surrogateRisk X D φ f -
            sInf (Set.range (fun g : (Fin d → ℝ) → ℝ => surrogateRisk X D φ g)) ∧
      surrogateRisk X D φ f -
          sInf (Set.range (fun g : (Fin d → ℝ) → ℝ => surrogateRisk X D φ g)) ≤
          paperPsi φ (θ - worstSurrogate X N D φ f lam ε) + ξ

end Audit.A3471s4
