import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s25

open scoped BigOperators

noncomputable def weightedAvg {N d : ℕ}
    (nk : Fin N → ℕ) (n : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin N, ((nk k : ℝ) / (n : ℝ)) • v k

noncomputable def proxGrad {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (wt : EuclideanSpace ℝ (Fin d))
    (wk : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (F k) (wk k) + μ • (wk k - wt)

noncomputable def claim_1 : Prop :=
  ∀ {N d : ℕ}
    (nk : Fin N → ℕ) (n : ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℝ) (wt : EuclideanSpace ℝ (Fin d))
    (wk : Fin N → EuclideanSpace ℝ (Fin d)),
    n = (∑ k : Fin N, nk k) →
    0 < n →
    0 < μ →
    weightedAvg nk n wk - wt =
      (-(1 / μ)) • weightedAvg nk n (fun k => gradient (F k) (wk k)) +
      (1 / μ) • weightedAvg nk n (proxGrad F μ wt wk)

end Audit.A3728s25
