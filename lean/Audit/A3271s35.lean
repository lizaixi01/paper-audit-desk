import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s35

noncomputable def sgnR (r : ℝ) : ℝ := if r < 0 then -1 else 1

noncomputable def dotV {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

noncomputable def lenV {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

noncomputable def signedCol {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin m) : Fin n → ℝ := fun i => s j * X j i

noncomputable def gramA {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : Matrix A A ℝ :=
  fun j l => dotV (signedCol X s j.1) (signedCol X s l.1)

noncomputable def quadA {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  ∑ j : A, ∑ l : A, (gramA X s A)⁻¹ j l

noncomputable def aConst {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : ℝ := (Real.sqrt (quadA X s A))⁻¹

noncomputable def wVec {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : A → ℝ :=
  fun j => aConst X s A * ∑ l : A, (gramA X s A)⁻¹ j l

noncomputable def uVec {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : Fin n → ℝ :=
  fun i => ∑ j : A, wVec X s A j * signedCol X s j.1 i

noncomputable def aVec {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) (j : Fin m) : ℝ := dotV (X j) (uVec X s A)

noncomputable def corrV {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ)
    (j : Fin m) : ℝ := dotV (X j) (fun i => y i - mu i)

noncomputable def olsProj {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) (y mu : Fin n → ℝ) : Fin n → ℝ :=
  fun i => mu i + ∑ j : A,
    (∑ l : A, (gramA X s A)⁻¹ j l *
      dotV (signedCol X s l.1) (fun k => y k - mu k)) * signedCol X s j.1 i

noncomputable def fullGram {n m : ℕ} (X : Fin m → Fin n → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := fun j l => dotV (X j) (X l)

noncomputable def olsBeta {n m : ℕ} (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    Fin m → ℝ := fun j => ∑ l : Fin m, (fullGram X)⁻¹ j l * dotV (X l) y

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ),
    (∀ j : Fin m, ∑ i, X j i = 0) →
    (∀ j : Fin m, ∑ i, X j i ^ 2 = 1) →
    (∑ i, y i = 0) →
    LinearIndependent ℝ X →
    ∀ (k : ℕ) (A : Finset (Fin m)) (s : Fin m → ℝ) (muPrev : Fin n → ℝ)
      (Chat gamma : ℝ),
      1 ≤ k → k ≤ m → A.card = k →
      (∀ j ∈ A, |corrV X y muPrev j| = Chat) →
      (∀ j : Fin m, |corrV X y muPrev j| ≤ Chat) →
      (∀ j ∈ A, s j = sgnR (corrV X y muPrev j)) →
      (∀ j : Fin m, s j = 1 ∨ s j = -1) →
      (∀ j ∈ A, dotV (signedCol X s j) (fun i => y i - muPrev i) = Chat) →
      (k < m →
        (0 < gamma ∧
          (∃ j ∉ A,
            gamma = (Chat - corrV X y muPrev j) / (aConst X s A - aVec X s A j) ∨
            gamma = (Chat + corrV X y muPrev j) / (aConst X s A + aVec X s A j)) ∧
          (∀ j ∉ A,
            (0 < (Chat - corrV X y muPrev j) / (aConst X s A - aVec X s A j) →
              gamma ≤ (Chat - corrV X y muPrev j) / (aConst X s A - aVec X s A j)) ∧
            (0 < (Chat + corrV X y muPrev j) / (aConst X s A + aVec X s A j) →
              gamma ≤ (Chat + corrV X y muPrev j) / (aConst X s A + aVec X s A j))))) →
      (k = m → gamma = Chat / aConst X s A) →
      let muNext : Fin n → ℝ := fun i => muPrev i + gamma * uVec X s A i
      let ybar : Fin n → ℝ := olsProj X s A y muPrev
      let gammaBar : ℝ := Chat / aConst X s A
      (∀ i, muNext i - muPrev i = (gamma / gammaBar) * (ybar i - muPrev i)) ∧
      (k < m → gamma < gammaBar ∧
        lenV (fun i => muNext i - muPrev i) < lenV (fun i => ybar i - muPrev i)) ∧
      (k = m → gamma = gammaBar ∧ gammaBar = Chat / aConst X s A ∧
        (∀ i, muNext i = ybar i) ∧
        (∀ j : Fin m,
          (if h : j ∈ A then s j * wVec X s A ⟨j, h⟩ else 0) = olsBeta X y j))

end Audit.A3271s35
