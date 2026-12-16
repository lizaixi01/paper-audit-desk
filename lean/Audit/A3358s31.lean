import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s31

open scoped BigOperators

noncomputable def paperDot {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, v i * w i

noncomputable def paperDesign {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (s : Fin m → ℝ) (j : Fin m) : Fin n → ℝ :=
  fun t => s j * X j t

noncomputable def paperGram {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ) : Matrix A A ℝ :=
  fun i j => paperDot (paperDesign X s i) (paperDesign X s j)

noncomputable def paperA {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ) : ℝ :=
  1 / Real.sqrt (∑ i : A, ∑ j : A, (paperGram X A s)⁻¹ i j)

noncomputable def paperWeight {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ) (i : A) : ℝ :=
  paperA X A s * ∑ j : A, (paperGram X A s)⁻¹ i j

noncomputable def paperU {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ) : Fin n → ℝ :=
  fun t => ∑ i : A, paperWeight X A s i * paperDesign X s i t

noncomputable def paperCorrelation {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y μ : Fin n → ℝ) (j : Fin m) : ℝ :=
  paperDot (X j) (y - μ)

noncomputable def paperMaxCorrelation {n m : ℕ}
    (X : Fin m → Fin n → ℝ) (y μ : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun j => |paperCorrelation X y μ j|))

noncomputable def paperInner {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ) (j : Fin m) : ℝ :=
  paperDot (X j) (paperU X A s)

noncomputable def paperCandidates {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y μ : Fin n → ℝ) (A : Finset (Fin m)) (s : Fin m → ℝ) : Set ℝ :=
  {r | ∃ j : Fin m, j ∉ A ∧
    ((0 < r ∧ r = (paperMaxCorrelation X y μ - paperCorrelation X y μ j) /
        (paperA X A s - paperInner X A s j)) ∨
     (0 < r ∧ r = (paperMaxCorrelation X y μ + paperCorrelation X y μ j) /
        (paperA X A s + paperInner X A s j)))}

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Fin n → ℝ) (y μ : Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ),
    (∑ i, y i = 0) →
    (∀ j : Fin m, ∑ i, X j i = 0) →
    (∀ j : Fin m, ∑ i, (X j i) ^ 2 = 1) →
    LinearIndependent ℝ X →
    (∀ j : Fin m, j ∈ A ↔
      |paperCorrelation X y μ j| = paperMaxCorrelation X y μ) →
    (∀ j : Fin m, j ∈ A → s j = Real.sign (paperCorrelation X y μ j)) →
    (paperCandidates X y μ A s).Nonempty →
    let Ĉ := paperMaxCorrelation X y μ
    let c := paperCorrelation X y μ
    let AA := paperA X A s
    let a := paperInner X A s
    let u := paperU X A s
    let γ := sInf (paperCandidates X y μ A s)
    let cγ := fun (g : ℝ) (j : Fin m) => c j - g * a j
    let joining := {g : ℝ | 0 < g ∧
      ∃ j : Fin m, j ∉ A ∧ |cγ g j| = Ĉ - g * AA}
    (∀ j : Fin m, j ∉ A →
      (AA - a j ≠ 0 →
        cγ ((Ĉ - c j) / (AA - a j)) j = Ĉ - ((Ĉ - c j) / (AA - a j)) * AA) ∧
      (AA + a j ≠ 0 →
        -cγ ((Ĉ + c j) / (AA + a j)) j = Ĉ - ((Ĉ + c j) / (AA + a j)) * AA)) ∧
    IsLeast joining γ ∧
    (∃ jh : Fin m, jh ∉ A ∧
      ((AA - a jh ≠ 0 ∧ γ = (Ĉ - c jh) / (AA - a jh)) ∨
       (AA + a jh ≠ 0 ∧ γ = (Ĉ + c jh) / (AA + a jh))) ∧
      |cγ γ jh| = Ĉ - γ * AA ∧
      paperMaxCorrelation X y (μ + γ • u) = Ĉ - γ * AA) ∧
    paperMaxCorrelation X y (μ + γ • u) = Ĉ - γ * AA

end Audit.A3358s31
