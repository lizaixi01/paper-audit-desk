import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s41

open scoped BigOperators

noncomputable def l2Norm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, (v j) ^ 2)

noncomputable def quadraticLoss (n d : ℕ)
    (Y : Fin n → ℝ) (X : Fin n → Fin d → ℝ) (β : Fin d → ℝ) : ℝ :=
  ((1 : ℝ) / (2 * (n : ℝ))) *
    (∑ i : Fin n, (Y i - (∑ j : Fin d, X i j * β j)) ^ 2)

noncomputable def penaltySum (d : ℕ)
    (penalty : ℝ → ℝ → ℝ) (lam : Fin d → ℝ) (β : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, penalty (lam j) (|β j|)

noncomputable def penaltyWeight {d : ℕ}
    (penalty : ℝ → ℝ → ℝ) (lam : Fin d → ℝ) (j : Fin d) (t : ℝ) : ℝ :=
  |derivWithin (fun u : ℝ => penalty (lam j) u) (Set.Ici (0 : ℝ)) t|

def penaltyDerivativeExists {d : ℕ}
    (penalty : ℝ → ℝ → ℝ) (lam : Fin d → ℝ) (j : Fin d) (t : ℝ) : Prop :=
  DifferentiableWithinAt ℝ
    (fun u : ℝ => penalty (lam j) u)
    (Set.Ici (0 : ℝ)) t

noncomputable def penalizedLeastSquares (n d : ℕ)
    (Y : Fin n → ℝ) (X : Fin n → Fin d → ℝ)
    (penalty : ℝ → ℝ → ℝ) (lam : Fin d → ℝ) (β : Fin d → ℝ) : ℝ :=
  quadraticLoss n d Y X β + penaltySum d penalty lam β

noncomputable def localLinearObjective (n d : ℕ)
    (Y : Fin n → ℝ) (X : Fin n → Fin d → ℝ)
    (penalty : ℝ → ℝ → ℝ) (lam : Fin d → ℝ)
    (k : ℕ) (βhat : ℕ → Fin d → ℝ) (β : Fin d → ℝ) : ℝ :=
  quadraticLoss n d Y X β +
    (∑ j : Fin d, penaltyWeight penalty lam j (|βhat k j|) * |β j|) +
    penaltySum d penalty lam (βhat k)

noncomputable def IsLocalLinearApproximationAt {d : ℕ}
    (F G : (Fin d → ℝ) → ℝ) (x0 : Fin d → ℝ) : Prop :=
  F x0 = G x0 ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      (∀ x : Fin d → ℝ,
        l2Norm (fun j => x j - x0 j) < δ →
          |F x - G x| ≤ ε * l2Norm (fun j => x j - x0 j)))

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (d : ℕ) (Y : Fin n → ℝ) (X : Fin n → Fin d → ℝ)
      (penalty : ℝ → ℝ → ℝ) (lam : Fin d → ℝ)
      (k : ℕ) (βhat : ℕ → Fin d → ℝ),
      (∀ j : Fin d,
        penaltyDerivativeExists penalty lam j (|βhat k j|)) →
      IsLocalLinearApproximationAt
        (penalizedLeastSquares n d Y X penalty lam)
        (localLinearObjective n d Y X penalty lam k βhat)
        (βhat k)

end Audit.A10236s41
