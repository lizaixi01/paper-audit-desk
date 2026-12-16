import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s19

open Matrix Complex

noncomputable def ρ_mat (d : ℕ) (lam : Fin d → ℝ) (v : Fin d → EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ j : Fin d, (lam j : ℂ) • (vecMulVec (v j) (star (v j)))

noncomputable def N_map (d d_out c : ℕ) (A : Fin c → Matrix (Fin d_out) (Fin d) ℂ)
    (σ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d_out) (Fin d_out) ℂ :=
  ∑ k : Fin c, A k * σ * (A k)ᴴ

def claim_1 : Prop :=
  ∀ (d d_out : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ),
    ρ.IsHermitian → ρ.trace = 1 →
    (∀ x : Fin d → ℂ, 0 ≤ (star x ⬝ᵥ ρ.mulVec x).re) →
    ∀ (N : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d_out) (Fin d_out) ℂ),
      (∃ (c : ℕ) (A : Fin c → Matrix (Fin d_out) (Fin d) ℂ),
        c ≤ d ^ 2 ∧
        (∑ k : Fin c, (A k)ᴴ * A k) = 1 ∧
        ∀ σ, N σ = N_map d d_out c A σ) →
      ∃ (c : ℕ) (A : Fin c → Matrix (Fin d_out) (Fin d) ℂ)
        (lam : Fin d → ℝ) (v : Fin d → EuclideanSpace ℂ (Fin d)),
        c ≤ d ^ 2 ∧
        (∑ k : Fin c, (A k)ᴴ * A k) = 1 ∧
        (∀ σ, N σ = N_map d d_out c A σ) ∧
        Orthonormal ℂ v ∧
        ρ = ρ_mat d lam v ∧
        N ρ = ∑ j : Fin d, ∑ k : Fin c,
          (lam j : ℂ) • (A k * vecMulVec (v j) (star (v j)) * (A k)ᴴ)

end Audit.A3828s19
