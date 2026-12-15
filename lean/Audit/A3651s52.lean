import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s52

open Matrix

noncomputable def larsC {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Fin m → ℝ := X.transpose *ᵥ (y - μ)

noncomputable def larsChat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    ℝ := sSup (Set.range (fun j : Fin m => |larsC X y μ j|))

noncomputable def larsAct {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Finset (Fin m) :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun j : Fin m => |larsC X y μ j| = larsChat X y μ)

noncomputable def larsXA {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Matrix (Fin n) (↑(larsAct X y μ)) ℝ :=
  Matrix.of (fun i j => Real.sign (larsC X y μ j.val) * X i j.val)

noncomputable def larsG {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Matrix (↑(larsAct X y μ)) (↑(larsAct X y μ)) ℝ :=
  (larsXA X y μ).transpose * larsXA X y μ

noncomputable def larsA {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) : ℝ :=
  (∑ i : ↑(larsAct X y μ), ∑ j : ↑(larsAct X y μ), (larsG X y μ)⁻¹ i j) ^ (-(1 / 2 : ℝ))

noncomputable def larsW {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    ↑(larsAct X y μ) → ℝ :=
  larsA X y μ • ((larsG X y μ)⁻¹ *ᵥ (fun _ => (1 : ℝ)))

noncomputable def larsU {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Fin n → ℝ := larsXA X y μ *ᵥ larsW X y μ

noncomputable def larsa {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Fin m → ℝ := X.transpose *ᵥ larsU X y μ

noncomputable def larsGammaBar {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    ℝ := larsChat X y μ / larsA X y μ

noncomputable def larsCandidates {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Set ℝ :=
  {r | 0 < r ∧ ∃ j : Fin m, j ∉ larsAct X y μ ∧
    (r = (larsChat X y μ - larsC X y μ j) / (larsA X y μ - larsa X y μ j) ∨
     r = (larsChat X y μ + larsC X y μ j) / (larsA X y μ + larsa X y μ j))}

noncomputable def larsGammaHat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    ℝ :=
  if larsAct X y μ = Finset.univ then larsGammaBar X y μ
  else sInf (larsCandidates X y μ)

noncomputable def larsMu {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => larsMu X y k + larsGammaHat X y (larsMu X y k) • larsU X y (larsMu X y k)

noncomputable def larsActk {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (k : ℕ) : Finset (Fin m) := larsAct X y (larsMu X y (k - 1))

noncomputable def larsXk {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (k : ℕ) :
    Matrix (Fin n) (↑(larsActk X y k)) ℝ := larsXA X y (larsMu X y (k - 1))

noncomputable def larsOLS {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  larsMu X y (k - 1) +
    larsXk X y k *ᵥ ((larsXk X y k).transpose * larsXk X y k)⁻¹ *ᵥ
      ((larsXk X y k).transpose *ᵥ (y - larsMu X y (k - 1)))

noncomputable def larsRho {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (k : ℕ) :
    ℝ := larsGammaHat X y (larsMu X y (k - 1)) / larsGammaBar X y (larsMu X y (k - 1))

noncomputable def empR2 {n : ℕ} (y μ : Fin n → ℝ) : ℝ :=
  1 - (∑ i : Fin n, (y i - μ i) ^ 2) / (∑ i : Fin n, (y i) ^ 2)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ),
    1 ≤ m → m ≤ n →
    (∑ i : Fin n, y i) = 0 →
    (∀ j : Fin m, (∑ i : Fin n, X i j) = 0) →
    (∀ j : Fin m, (∑ i : Fin n, (X i j) ^ 2) = 1) →
    LinearIndependent ℝ (fun j : Fin m => (fun i : Fin n => X i j)) →
    (∑ i : Fin n, (y i) ^ 2) ≠ 0 →
    (∀ k : ℕ, k < m → (larsCandidates X y (larsMu X y k)).Nonempty) →
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      empR2 y (larsOLS X y k) - empR2 y (larsMu X y k) =
        (1 - (larsRho X y k) ^ 2) / (larsRho X y k * (2 - larsRho X y k)) *
          (empR2 y (larsMu X y k) - empR2 y (larsMu X y (k - 1)))

end Audit.A3651s52
