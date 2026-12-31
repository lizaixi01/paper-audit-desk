import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s1

noncomputable def l2Sq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, v i ^ 2

noncomputable def l1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |v i|

noncomputable def dotVec {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, u i * v i

def supportedOn {p : ℕ} (T : Finset (Fin p)) (c : Fin p → ℝ) : Prop :=
  ∀ i : Fin p, i ∉ T → c i = 0

def IsSparse {p : ℕ} (β : Fin p → ℝ) (S : ℕ) : Prop :=
  ∃ T : Finset (Fin p), T.card ≤ S ∧ supportedOn T β

noncomputable def restrictedIsometryBound {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) (d : ℝ) : Prop :=
  ∀ T : Finset (Fin p), T.card ≤ S → ∀ c : Fin p → ℝ,
    supportedOn T c →
      (1 - d) * l2Sq c ≤ l2Sq (Matrix.mulVec X c) ∧
      l2Sq (Matrix.mulVec X c) ≤ (1 + d) * l2Sq c

noncomputable def deltaConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {d : ℝ | restrictedIsometryBound X S d}

noncomputable def restrictedOrthogonalityBound {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) (t : ℝ) : Prop :=
  ∀ T T' : Finset (Fin p), Disjoint T T' →
    T.card ≤ S → T'.card ≤ S' →
    ∀ c c' : Fin p → ℝ, supportedOn T c → supportedOn T' c' →
      |dotVec (Matrix.mulVec X c) (Matrix.mulVec X c')| ≤
        t * Real.sqrt (l2Sq c) * Real.sqrt (l2Sq c')

noncomputable def thetaConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : ℝ :=
  sInf {t : ℝ | restrictedOrthogonalityBound X S S' t}

noncomputable def unitNormColumns {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ j : Fin p, l2Sq (fun i : Fin n => X i j) = 1

noncomputable def residualCorrelation {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (βtilde : Fin p → ℝ) : Fin p → ℝ :=
  Matrix.mulVec (Matrix.transpose X)
    (fun i : Fin n => y i - (Matrix.mulVec X βtilde) i)

def IsFeasible {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam σ : ℝ) (βtilde : Fin p → ℝ) : Prop :=
  ∀ i : Fin p, |residualCorrelation X y βtilde i| ≤ lam * σ

def IsDantzigSelector {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam σ : ℝ) (βhat : Fin p → ℝ) : Prop :=
  IsFeasible X y lam σ βhat ∧
    ∀ βtilde : Fin p → ℝ,
      IsFeasible X y lam σ βtilde → l1Norm βhat ≤ l1Norm βtilde

noncomputable def coefficientC1 {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  4 / (1 - deltaConstant X S - thetaConstant X S (2 * S))

noncomputable def selectorBound {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (β βhat : Fin p → ℝ)
    (S : ℕ) (σ lam : ℝ) : Prop :=
  l2Sq (fun j : Fin p => βhat j - β j) ≤
    (coefficientC1 X S) ^ 2 * lam ^ 2 * (S : ℝ) * σ ^ 2

noncomputable def gaussianNoise (n : ℕ) (σ : ℝ) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n =>
    ProbabilityTheory.gaussianReal (0 : ℝ) ⟨σ ^ 2, sq_nonneg σ⟩)

noncomputable def claim_1 : Prop :=
  ∀ (n p S : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (β : Fin p → ℝ) (σ : ℝ),
    3 * S ≤ p →
    unitNormColumns X →
    0 ≤ σ →
    IsSparse β S →
    deltaConstant X (2 * S) + thetaConstant X S (2 * S) < 1 →
      ∀ a : ℝ, 0 ≤ a →
        gaussianNoise n σ
          {z : Fin n → ℝ |
            ∀ βhat : Fin p → ℝ,
              IsDantzigSelector X
                (fun i : Fin n => (Matrix.mulVec X β) i + z i)
                (Real.sqrt (2 * (1 + a) * Real.log (p : ℝ)))
                σ βhat →
              selectorBound X β βhat S σ
                (Real.sqrt (2 * (1 + a) * Real.log (p : ℝ)))} >
          ENNReal.ofReal
            (1 - 1 / (Real.sqrt (Real.pi * Real.log (p : ℝ)) *
              Real.rpow (p : ℝ) a))

end Audit.A10232s1
