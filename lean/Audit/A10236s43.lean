import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s43

open scoped BigOperators
open scoped Classical

noncomputable def scadDeriv (a lam : ℝ) (x : {t : ℝ // 0 ≤ t}) : ℝ :=
  if (x : ℝ) ≤ lam then lam
  else lam * (max (a * lam - (x : ℝ)) 0 / ((a - 1) * lam))

noncomputable def scadWeight (a lam beta : ℝ) : ℝ :=
  abs (scadDeriv a lam ⟨abs beta, abs_nonneg beta⟩)

noncomputable def quadraticLoss (n d : ℕ) (y : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin d) ℝ) (beta : Fin d → ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) *
    (∑ i : Fin n, (y i - (∑ j : Fin d, x i j * beta j)) ^ 2)

noncomputable def weightedL1Objective (n d : ℕ) (y : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin d) ℝ) (w : Fin d → ℝ) (beta : Fin d → ℝ) : ℝ :=
  quadraticLoss n d y x beta + (∑ j : Fin d, w j * abs (beta j))

noncomputable def lassoObjective (n d : ℕ) (y : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin d) ℝ) (lam : ℝ) (beta : Fin d → ℝ) : ℝ :=
  quadraticLoss n d y x beta + lam * (∑ j : Fin d, abs (beta j))

noncomputable def scadLlaObjective (n d : ℕ) (y : Fin n → ℝ)
    (x : Matrix (Fin n) (Fin d) ℝ) (a lam : ℝ)
    (betaPrev beta : Fin d → ℝ) : ℝ :=
  weightedL1Objective n d y x
    (fun j : Fin d => scadWeight a lam (betaPrev j)) beta

def IsMinimizer {d : ℕ} (f : (Fin d → ℝ) → ℝ) (beta : Fin d → ℝ) : Prop :=
  ∀ gamma : Fin d → ℝ, f beta ≤ f gamma

def claim_1 : Prop :=
  ∀ (n d : ℕ) (y : Fin n → ℝ) (x : Matrix (Fin n) (Fin d) ℝ) (a lam : ℝ),
    0 < n → 0 < d → 2 < a → 0 < lam →
      (∀ beta : Fin d → ℝ,
        scadLlaObjective n d y x a lam (0 : Fin d → ℝ) beta =
          lassoObjective n d y x lam beta) ∧
      (∀ beta : Fin d → ℝ,
        IsMinimizer (scadLlaObjective n d y x a lam (0 : Fin d → ℝ)) beta ↔
          IsMinimizer (lassoObjective n d y x lam) beta)

end Audit.A10236s43
