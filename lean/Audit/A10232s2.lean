import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s2

open scoped BigOperators

noncomputable def sqNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

noncomputable def l1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |v i|

noncomputable def dotVec {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, u i * v i

noncomputable def matVec {n p : ℕ} (X : Fin n → Fin p → ℝ) (c : Fin p → ℝ) :
    Fin n → ℝ :=
  fun i : Fin n => ∑ j : Fin p, X i j * c j

noncomputable def Xstar {n p : ℕ} (X : Fin n → Fin p → ℝ) (r : Fin n → ℝ) :
    Fin p → ℝ :=
  fun j : Fin p => ∑ i : Fin n, X i j * r i

def supportIn {p : ℕ} (T : Finset (Fin p)) (c : Fin p → ℝ) : Prop :=
  ∀ j : Fin p, j ∉ T → c j = 0

def Sparse {p : ℕ} (S : ℕ) (beta : Fin p → ℝ) : Prop :=
  ∃ T : Finset (Fin p), T.card ≤ S ∧ supportIn T beta

noncomputable def deltaConst (n p k : ℕ) (X : Fin n → Fin p → ℝ) : ℝ :=
  sInf {d : ℝ |
    0 ≤ d ∧
      ∀ (T : Finset (Fin p)) (c : Fin p → ℝ),
        T.card ≤ k →
        supportIn T c →
          (1 - d) * sqNorm c ≤ sqNorm (matVec X c) ∧
          sqNorm (matVec X c) ≤ (1 + d) * sqNorm c}

noncomputable def thetaConst (n p k l : ℕ) (X : Fin n → Fin p → ℝ) : ℝ :=
  sInf {d : ℝ |
    0 ≤ d ∧
      ∀ (T T' : Finset (Fin p)) (c c' : Fin p → ℝ),
        T ∩ T' = ∅ →
        T.card ≤ k →
        T'.card ≤ l →
        supportIn T c →
        supportIn T' c' →
          |dotVec (matVec X c) (matVec X c')| ≤
            d * Real.sqrt (sqNorm c) * Real.sqrt (sqNorm c')}

noncomputable def Czero (delta theta : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (1 + (1 - delta ^ 2) / (1 - delta - theta)) +
    (1 + 1 / Real.sqrt 2) * (1 + delta) ^ 2 / (1 - delta - theta)

noncomputable def Ctwo (delta theta : ℝ) : ℝ :=
  2 * Czero delta theta / (1 - delta - theta) +
    2 * theta * (1 + delta) / (1 - delta - theta) ^ 2 +
    (1 + delta) / (1 - delta - theta)

def IsFeasible {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (lambdaP sigma : ℝ) (b : Fin p → ℝ) : Prop :=
  ∀ j : Fin p,
    |Xstar X (fun i : Fin n => y i - matVec X b i) j| ≤ lambdaP * sigma

def IsDantzigSelector {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (lambdaP sigma : ℝ) (b : Fin p → ℝ) : Prop :=
  IsFeasible X y lambdaP sigma b ∧
    ∀ c : Fin p → ℝ,
      IsFeasible X y lambdaP sigma c → l1Norm b ≤ l1Norm c

noncomputable def gaussianDensity (n : ℕ) (sigma : ℝ)
    (z : Fin n → ℝ) : ENNReal :=
  ∏ i : Fin n,
    ENNReal.ofReal
      ((1 / (sigma * Real.sqrt (2 * Real.pi))) *
        Real.exp (-((z i) ^ 2) / (2 * sigma ^ 2)))

noncomputable def gaussianMeasure (n : ℕ) (sigma : ℝ) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  (MeasureTheory.volume).withDensity (gaussianDensity n sigma)

noncomputable def claim_1 : Prop :=
  ∀ (n p S : ℕ) (X : Fin n → Fin p → ℝ) (beta : Fin p → ℝ)
    (t a sigma : ℝ),
    1 ≤ n →
    2 ≤ p →
    1 ≤ S →
    3 * S ≤ p →
    0 < t →
    0 ≤ a →
    0 < sigma →
    (∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = 1) →
    Sparse S beta →
    deltaConst n p (2 * S) X + thetaConst n p S (2 * S) X < 1 - t →
    let deltaP := deltaConst n p (2 * S) X;
    let thetaP := thetaConst n p S (2 * S) X;
    let lambdaP :=
      (Real.sqrt (1 + a) + t⁻¹) * Real.sqrt (2 * Real.log (p : ℝ));
    let bound :=
      (Ctwo deltaP thetaP) ^ 2 * lambdaP ^ 2 *
        (sigma ^ 2 + ∑ i : Fin p, min ((beta i) ^ 2) (sigma ^ 2));
    (gaussianMeasure n sigma) {z : Fin n → ℝ |
      (∃ b : Fin p → ℝ,
        IsDantzigSelector X (fun i : Fin n => matVec X beta i + z i)
          lambdaP sigma b) ∧
      (∀ b : Fin p → ℝ,
        IsDantzigSelector X (fun i : Fin n => matVec X beta i + z i)
          lambdaP sigma b →
          sqNorm (fun j : Fin p => b j - beta j) ≤ bound)} >
      ENNReal.ofReal
        (1 - (Real.sqrt (Real.pi * Real.log (p : ℝ)) *
          Real.rpow (p : ℝ) a)⁻¹)

end Audit.A10232s2
