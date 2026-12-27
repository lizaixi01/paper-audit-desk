import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9438s1

abbrev State (N : ℕ) : Type :=
  (Fin N → ℝ) × (Fin N → Fin N → ℝ)

def IsValidIndicator {N : ℕ} (X : State N) : Prop :=
  ∀ i : Fin N, X.1 i = 0 ∨ X.1 i = 1

noncomputable def omegaSize {N : ℕ} (X : State N) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (fun i : Fin N => X.1 i)

noncomputable def expectedK {N : ℕ} (μ : MeasureTheory.Measure (State N)) : ℝ :=
  MeasureTheory.integral μ (fun X : State N => omegaSize X)

noncomputable def l1Norm {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (fun i : Fin N => |v i|)

noncomputable def rowDot {N : ℕ} (X : State N) (g : Fin N → ℝ) (i : Fin N) : ℝ :=
  Finset.sum (Finset.univ : Finset (Fin N)) (fun j : Fin N => X.2 i j * g j)

noncomputable def Fmul {N : ℕ} (X : State N) (g : Fin N → ℝ) (i : Fin N) : ℝ :=
  X.1 i * rowDot X g i

def sameMeasurements {N : ℕ} (X : State N) (f g : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, Fmul X g i = Fmul X f i

def IsL1Minimizer {N : ℕ} (X : State N) (f g : Fin N → ℝ) : Prop :=
  sameMeasurements X f g ∧
    ∀ q : Fin N → ℝ, sameMeasurements X f q → l1Norm g ≤ l1Norm q

def SupportedOn {N : ℕ} (T : Finset (Fin N)) (v : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, i ∉ T → v i = 0

noncomputable def indComplement {N : ℕ} (T : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ T then 0 else 1

noncomputable def outsideL1 {N : ℕ} (T : Finset (Fin N)) (v : Fin N → ℝ) : ℝ :=
  l1Norm (fun i : Fin N => v i * indComplement T i)

def IsRowCombination {N : ℕ} (X : State N) (P : Fin N → ℝ) : Prop :=
  ∃ V : Fin N → ℝ, ∀ j : Fin N,
    P j = Finset.sum (Finset.univ : Finset (Fin N))
      (fun i : Fin N => V i * (X.1 i * X.2 i j))

def TK {N : ℕ} (T : Finset (Fin N)) (K alpha lam : ℝ) : Prop :=
  (T.card : ℝ) ≤ alpha * K / lam

def ERPAt (N : ℕ) (μ : MeasureTheory.Measure (State N))
    (lam alpha rho C : ℝ) : Prop :=
  0 < C ∧
    ∀ (T : Finset (Fin N)) (sigma : Fin N → ℝ),
      TK T (expectedK μ) alpha lam →
      (∀ t : Fin N, t ∈ T → |sigma t| = 1) →
      (1 - C * Real.rpow (N : ℝ) (-(rho / alpha))) ≤
        (μ {X : State N |
          ∃ P : Fin N → ℝ,
            (∀ t : Fin N, t ∈ T → P t = sigma t) ∧
            IsRowCombination X P ∧
            (∀ t : Fin N, t ∉ T → |P t| ≤ (1 / 2 : ℝ))}).toReal

def ObeysERPWith (μ : (N : ℕ) → MeasureTheory.Measure (State N))
    (lam rho : ℝ) : Prop :=
  0 < lam ∧ 0 < rho ∧
  (∀ N : ℕ, 0 < N → MeasureTheory.IsProbabilityMeasure (μ N)) ∧
  (∀ N : ℕ, 0 < N →
    (μ N) {X : State N |
      ¬ (IsValidIndicator X ∧
        (1 : ℝ) ≤ omegaSize X ∧
        omegaSize X ≤ (N : ℝ))} = 0) ∧
  ∃ alpha0 : ℝ, 0 < alpha0 ∧
    ∀ alpha : ℝ, 0 < alpha → alpha ≤ alpha0 →
      ∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 0 < N →
          ERPAt N (μ N) lam alpha rho C

def claim_1 : Prop :=
  ∀ (μ : (N : ℕ) → MeasureTheory.Measure (State N)) (lam rho : ℝ),
    0 < lam → 0 < rho → ObeysERPWith μ lam rho →
    ∃ alpha0 : ℝ, 0 < alpha0 ∧
      ∀ (alpha : ℝ), 0 < alpha → alpha ≤ alpha0 →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ), 0 < N →
            ∀ (f f0 h : Fin N → ℝ) (T : Finset (Fin N)),
              f = f0 + h →
              SupportedOn T f0 →
              TK T (expectedK (μ N)) alpha lam →
              (1 - C * Real.rpow (N : ℝ) (-(rho / alpha))) ≤
                ((μ N) {X : State N |
                  ∀ g : Fin N → ℝ,
                    IsL1Minimizer X f g →
                      outsideL1 T g ≤ 4 * l1Norm h}).toReal

end Audit.A9438s1
