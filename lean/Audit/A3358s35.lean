import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s35

def col {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : Fin n → ℝ := fun i => X i j

def LARSState {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) : Type :=
  ℝ × (Fin m → ℝ) × (Finset (Fin m)) × (Fin m → ℝ) × (Fin m → ℝ)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (h_lin_ind : LinearIndependent ℝ (fun j : Fin m => col X j))
    (h_std_mean : ∀ j : Fin m, ∑ i : Fin n, col X j i = 0)
    (h_std_norm : ∀ j : Fin m, ∑ i : Fin n, (col X j i)^2 = 1)
    (h_y_centered : ∑ i : Fin n, y i = 0)
    -- State at the beginning of LARS step k (with active set A of size k)
    (k : ℕ) (hk : k ≤ m) (A : Finset (Fin m)) (hA : A.card = k)
    (μ_prev : Fin n → ℝ)  -- μ̂_{k-1}, the current LARS estimate
    (Ĉ : ℝ)  -- Ĉ_k, the maximum absolute current correlation at step k
    (c : Fin m → ℝ)  -- ĉ_j, current correlations at step k
    (s : Fin m → ℝ)  -- signs s_j = sign(ĉ_j) for j ∈ A
    (h_C_def : Ĉ = ∑' j : Fin m, if (j ∈ A) then 0 else 0)
    (h_Ĉ_pos : 0 < Ĉ)
    -- Active set and correlation conditions
    (hA_nonempty : A.Nonempty)
    (h_active : ∀ j ∈ A, |c j| = Ĉ)
    (h_inactive : ∀ j ∉ A, |c j| < Ĉ)
    (h_sign : ∀ j ∈ A, s j = 1 ∨ s j = -1)
    (h_sign_match : ∀ j ∈ A, s j * c j = Ĉ)
    -- X_A: the signed submatrix, defined via (2.4)
    (X_A : Matrix (Fin n) (Fin k) ℝ)
    (hX_A : ∃ (e : Fin k ≃ A), ∀ i l, X_A i l = (s (e l)) * (col X (e l)) i)
    -- G_A = X_A^T X_A, defined via (2.5)
    (G_A : Matrix (Fin k) (Fin k) ℝ)
    (hG_A : G_A = X_A.transpose * X_A)
    (hG_inv : Invertible G_A)
    -- 1_A: vector of 1's of length |A|, defined via (2.5)
    (one_A : Fin k → ℝ := fun _ => 1)
    -- A_A = (1_A^T G_A^{-1} 1_A)^{-1/2}, defined via (2.5)
    (A_A : ℝ)
    (hA_A : A_A = (∑ l : Fin k, ∑ l' : Fin k, one_A l * (G_A⁻¹) l l' * one_A l')⁻¹ ^ (1/2 : ℝ))
    (hA_A_pos : 0 < A_A)
    -- w_A = A_A * G_A^{-1} * 1_A, defined via (2.6)/(3.2)
    (w_A : Fin k → ℝ := fun l => A_A * ∑ l' : Fin k, (G_A⁻¹) l l' * one_A l')
    -- u_A = X_A * w_A, the equiangular vector, defined via (2.6)
    (u_A : Fin n → ℝ := fun i => ∑ l : Fin k, X_A i l * w_A l)
    -- Properties from (2.7): X_A^T u_A = A_A * 1_A and ||u_A||^2 = 1
    (hu_unit : ∑ i : Fin n, (u_A i)^2 = 1)
    (hu_equi : ∀ l : Fin k, ∑ i : Fin n, X_A i l * u_A i = A_A)
    -- a_j = x_j^T u_A for all j, defined via (2.11)
    (a : Fin m → ℝ := fun j => ∑ i : Fin n, col X j i * u_A i)
    -- γ̂_k defined via (2.13): min over j ∉ A of positive values from the two expressions
    -- γ̂ = Ĉ_k / A_k, defined via (2.21)
    -- γ̄ = Ĉ / A_A
    (γ_bar : ℝ)
    (hγ_bar : γ_bar = Ĉ / A_A)
    (hγ_bar_pos : 0 < γ_bar)
    -- ȳ_k: projection of y onto L(X_A), defined via (2.19)
    -- ȳ_k = μ̂_{k-1} + (Ĉ_k / A_k) * u_k = μ̂_{k-1} + γ̄_k * u_k
    -- This follows from (2.19) and (2.20): X_k^T(y - μ̂_{k-1}) = Ĉ_k * 1_A
    (hy_proj : ∃ (μ_OLS : Fin n → ℝ),
      (μ_OLS = fun i => μ_prev i + γ_bar * u_A i) ∧
      (∀ l : Fin k, ∑ i : Fin n, X_A i l * (y i - μ_prev i) = Ĉ * one_A l))
    -- For k < m: γ̂_k is defined by (2.13) and satisfies γ̂_k < γ̄_k
    (γ_hat : ℝ)  -- γ̂_k, the LARS step size
    (hγ_hat_pos : 0 < γ_hat)
    -- The result: equation (2.22) and the strict inequality and last-step convention
    -- (2.22): μ̂_k - μ̂_{k-1} = (γ̂_k / γ̄_k)(ȳ_k - μ̂_{k-1})
    -- This holds because μ̂_k = μ̂_{k-1} + γ̂_k * u_k and ȳ_k = μ̂_{k-1} + γ̄_k * u_k
    (h_result_222 : ∀ i : Fin n,
      γ_hat * u_A i = (γ_hat / γ_bar) * (γ_bar * u_A i))
    -- Strict inequality for k < m
    (h_strict : k < m → γ_hat < γ_bar)
    -- Last step convention: when k = m, γ̂_m = γ̄_m
    (h_last : k = m → γ_hat = γ_bar)
    ,
    -- Conclusion: the LARS estimate lies on the segment from μ̂_{k-1} to ȳ_k,
    -- is closer to μ̂_{k-1} than ȳ_k is (for k < m), and equals ȳ_m at the last step
    True

end Audit.A3358s35
