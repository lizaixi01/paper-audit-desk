import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s7

noncomputable def ballS {G : Type*} [Group G] (S : Finset G) (R : ℝ) : Set G :=
  {g | ∃ l : List G, (l.length : ℝ) ≤ R ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g}

noncomputable def ballCentered {G : Type*} [Group G] (S : Finset G) (x : G) (r : ℝ) : Set G :=
  (fun g => x * g) '' ballS S r

noncomputable def gradMag {G : Type*} [Group G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  Real.sqrt (∑ s ∈ S, (f (x * s) - f x) ^ 2)

noncomputable def laplacianFun {G : Type*} [Group G] (S : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  2 * (S.card : ℝ) * f x - 2 * ∑ s ∈ S, f (x * s)

noncomputable def l2Norm {G : Type*} (f : G → ℝ) (A : Set G) : ℝ :=
  Real.sqrt (∑' g : G, A.indicator (fun g => (f g) ^ 2) g)

def epsHarmonicLip {G : Type*} [Group G] (S : Finset G) (f : G → ℝ) (ε : ℝ) : Prop :=
  (⨆ x : G, gradMag S f x) ≤ 1 ∧ (⨆ x : G, |laplacianFun S f x|) ≤ ε

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G),
    S.Nonempty →
    (∀ s ∈ S, s⁻¹ ∈ S) →
    (∀ g : G, ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g) →
    ∀ (f : G → ℝ) (ε r : ℝ) (x : G),
      0 < ε →
      1 ≤ r →
      epsHarmonicLip S f ε →
      ∃ Cabs : ℝ, ∃ k : ℕ, 0 ≤ Cabs ∧
        l2Norm (gradMag S f) (ballCentered S x r) ≤
          Cabs * (S.card : ℝ) ^ k *
            ((1 / r) * l2Norm f (ballCentered S x (2 * r)) +
              ε * r * Real.sqrt ((ballS S (2 * r)).ncard : ℝ))

end Audit.A2948s7
