import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s74

/-- The j-th covariate (column) of the design matrix. -/
def cvec {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : Fin n → ℝ :=
  fun i => X i j

/-- Current correlation c_j = x_j' (y - X beta). -/
def corr {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (β : Fin m → ℝ)
    (j : Fin m) : ℝ :=
  ∑ i, X i j * (y i - ∑ k, X i k * β k)

/-- Sign of a real number. -/
noncomputable def sgn (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

/-- Maximum absolute current correlation C-hat. -/
noncomputable def corrMax {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : ℝ :=
  sSup {r | ∃ j, |corr X y β j| = r}

/-- Gram matrix G_A = X_A' X_A of the signed active columns s_j x_j. -/
noncomputable def gram {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (β : Fin m → ℝ)
    (A : Finset (Fin m)) : Matrix (↥A) (↥A) ℝ :=
  Matrix.of fun a b =>
    sgn (corr X y β a.val) * sgn (corr X y β b.val) * ∑ i, X i a.val * X i b.val

/-- A_A = (1' G_A^{-1} 1)^{-1/2}. -/
noncomputable def AAval {m : ℕ} {A : Finset (Fin m)} (Ginv : Matrix (↥A) (↥A) ℝ) : ℝ :=
  1 / Real.sqrt (∑ a, ∑ b, Ginv a b)

/-- Membership in A_1 = { j : beta_hat_j ≠ 0 }. -/
def InA1 {m : ℕ} (β : Fin m → ℝ) (j : Fin m) : Prop := β j ≠ 0

/-- Membership in A_0 = { j : beta_hat_j = 0 and |c_hat_j| = C-hat }. -/
def InA0 {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (β : Fin m → ℝ)
    (j : Fin m) : Prop :=
  β j = 0 ∧ |corr X y β j| = corrMax X y β

/-- The equiangular direction d_A = S_A w_A, d_{A^c} = 0,
where w_A = A_A G_A^{-1} 1_A. -/
noncomputable def eqDir {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (β : Fin m → ℝ)
    (A : Finset (Fin m)) (Ginv : Matrix (↥A) (↥A) ℝ) (j : Fin m) : ℝ :=
  if h : j ∈ A then sgn (corr X y β j) * AAval Ginv * ∑ b, Ginv ⟨j, h⟩ b else 0

/-- S(gamma) = || y - X beta(gamma) ||^2 with beta(gamma) = beta + gamma d. -/
def Sfun {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β d : Fin m → ℝ) (γ : ℝ) : ℝ :=
  ∑ i, (y i - ∑ k, X i k * (β k + γ * d k)) ^ 2

/-- T(gamma) = sum_j | beta_j(gamma) |. -/
def Tfun {m : ℕ} (β d : Fin m → ℝ) (γ : ℝ) : ℝ :=
  ∑ j, |β j + γ * d j|

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (β d : Fin m → ℝ)
    (A : Finset (Fin m)) (Ginv : Matrix (↥A) (↥A) ℝ) (γ : ℝ),
    -- global conventions of the paper:
    -- the response has mean 0, the covariates have mean 0 and unit length,
    -- and the covariate vectors are linearly independent
    (∑ i, y i = 0) →
    (∀ j, ∑ i, X i j = 0 ∧ ∑ i, (X i j) ^ 2 = 1) →
    LinearIndependent ℝ (fun j => cvec X j) →
    -- the active set is nonempty and its Gram matrix is invertible
    A.Nonempty →
    Ginv * gram X y β A = 1 ∧ gram X y β A * Ginv = 1 →
    0 < ∑ a, ∑ b, Ginv a b →
    -- beta is a Lasso solution: current correlations agree in sign with
    -- the nonzero coefficients (Lemma 5 of the paper)
    (∀ j, InA1 β j → corr X y β j = corrMax X y β * sgn (β j)) →
    -- A is the current active set for the Lasso, with A ⊆ A_10
    (∀ j ∈ A, InA1 β j ∨ InA0 X y β j) →
    -- the support of d is confined to A_10
    (∀ j, (¬ InA1 β j ∧ ¬ InA0 X y β j) → d j = 0) →
    (∀ j, InA0 X y β j → 0 ≤ d j) →
    0 < γ →
    (∀ j, InA1 β j → sgn (β j + γ * d j) = sgn (β j)) →
    (Sfun X y β d γ - Sfun X y β d 0 ≥
        -2 * corrMax X y β * (Tfun β d γ - Tfun β d 0)
          + (AAval Ginv) ^ 2 * (Tfun β d γ - Tfun β d 0) ^ 2
      ∧ ((∀ j, d j = eqDir X y β A Ginv j) →
          Sfun X y β d γ - Sfun X y β d 0 =
            -2 * corrMax X y β * (Tfun β d γ - Tfun β d 0)
              + (AAval Ginv) ^ 2 * (Tfun β d γ - Tfun β d 0) ^ 2))

end Audit.A3358s74
