import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s31

noncomputable def larsCurrentCorr {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y μ : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin n, X i j * (y i - μ i)

noncomputable def larsMaxCorr {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y μ : Fin n → ℝ) : ℝ :=
  sSup ((fun j => |larsCurrentCorr X y μ j|) '' Set.univ)

noncomputable def larsActiveSet {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y μ : Fin n → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => |larsCurrentCorr X y μ j| = larsMaxCorr X y μ)

noncomputable def larsGram {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    if i ∈ A ∧ j ∈ A then
      s i * s j * ∑ k : Fin n, X k i * X k j
    else if i = j then 1 else 0

noncomputable def larsA {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ A, (larsGram X s A)⁻¹ i j) ^ (-(1 : ℝ) / 2)

noncomputable def larsW {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  larsA X s A * ∑ k ∈ A, (larsGram X s A)⁻¹ j k

noncomputable def larsU {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) (i : Fin n) : ℝ :=
  ∑ j ∈ A, X i j * s j * larsW X s A j

noncomputable def larsAInner {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  ∑ i : Fin n, X i j * larsU X s A i

noncomputable def larsStep {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y μ : Fin n → ℝ) (s : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  sInf {g : ℝ | 0 < g ∧
    ∃ j ∉ A,
      g = (larsMaxCorr X y μ - larsCurrentCorr X y μ j) /
          (larsA X s A - larsAInner X s A j) ∨
      g = (larsMaxCorr X y μ + larsCurrentCorr X y μ j) /
          (larsA X s A + larsAInner X s A j)}

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ)
    (s : Fin m → ℝ) (A : Finset (Fin m)),
    LinearIndependent ℝ (fun j : Fin m => fun i : Fin n => X i j) →
    (∀ j : Fin m, ∑ i : Fin n, X i j = 0) →
    (∀ j : Fin m, ∑ i : Fin n, (X i j) ^ 2 = 1) →
    (∑ i : Fin n, y i = 0) →
    A = larsActiveSet X y μ →
    A.Nonempty →
    A ≠ Finset.univ →
    (∀ j ∈ A, s j = 1 ∨ s j = -1) →
    (∀ j ∈ A, s j * larsCurrentCorr X y μ j = larsMaxCorr X y μ) →
    ∃ jhat : Fin m,
      jhat ∉ A ∧
      (larsStep X y μ s A =
          (larsMaxCorr X y μ - larsCurrentCorr X y μ jhat) /
            (larsA X s A - larsAInner X s A jhat) ∨
       larsStep X y μ s A =
          (larsMaxCorr X y μ + larsCurrentCorr X y μ jhat) /
            (larsA X s A + larsAInner X s A jhat)) ∧
      0 < larsStep X y μ s A ∧
      (∃ j ∉ A,
        |larsCurrentCorr X y μ j -
            larsStep X y μ s A * larsAInner X s A j| =
          larsMaxCorr X y μ - larsStep X y μ s A * larsA X s A) ∧
      (∀ g : ℝ, 0 < g →
        (∃ j ∉ A,
          |larsCurrentCorr X y μ j - g * larsAInner X s A j| =
            larsMaxCorr X y μ - g * larsA X s A) →
        larsStep X y μ s A ≤ g) ∧
      larsActiveSet X y
          (fun i => μ i + larsStep X y μ s A * larsU X s A i) =
        insert jhat A ∧
      larsMaxCorr X y
          (fun i => μ i + larsStep X y μ s A * larsU X s A i) =
        larsMaxCorr X y μ - larsStep X y μ s A * larsA X s A

end Audit.A3358s31
