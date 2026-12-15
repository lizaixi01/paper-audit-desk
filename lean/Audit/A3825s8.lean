import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s8

noncomputable def dmcApply (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ)
    (n : ℕ) (y : Fin n → Fin dO) (x : Fin n → Fin dI) : ℝ :=
  ∏ i : Fin n, N (y i) (x i)

noncomputable def constrainedMutualInfo (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ)
    (q : Fin dI → ℝ) : ℝ :=
  ∑ x : Fin dI, ∑ y : Fin dO,
    if q x * N y x = 0 then 0
    else q x * N y x * Real.logb 2 (N y x / (∑ x' : Fin dI, q x' * N y x'))

def claim_1 : Prop :=
  ∀ (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ),
    (∀ y x, 0 ≤ N y x) →
    (∀ x, ∑ y : Fin dO, N y x = 1) →
    ∀ (q : Fin dI → ℝ),
      (∀ x, 0 ≤ q x) →
      (∑ x : Fin dI, q x = 1) →
      ∀ (Q : ∀ n : ℕ, (Fin n → Fin dI) → ℝ),
        (∀ n x, 0 ≤ Q n x) →
        (∀ n, ∑ x : Fin n → Fin dI, Q n x = 1) →
        (∀ n, ∀ i : Fin n, ∀ a : Fin dI,
          ∑ x : Fin n → Fin dI, (if x i = a then Q n x else 0) = q a) →
        ∀ ε : ℝ, 0 < ε →
        ∃ (r : ℕ → ℕ)
          (enc : ∀ n : ℕ, (Fin (r n) → Bool) → (Fin n → Fin dI) → List Bool)
          (dec : ∀ n : ℕ, (Fin (r n) → Bool) → List Bool → (Fin n → Fin dO)),
          (∀ n, ∀ x : Fin n → Fin dI, ∀ y : Fin n → Fin dO,
            (∑ R : Fin (r n) → Bool,
              (if dec n R (enc n R x) = y then (1 : ℝ) else 0)) / (2 : ℝ) ^ (r n)
              = dmcApply dI dO N n y x)
          ∧ Filter.Tendsto
            (fun n : ℕ =>
              ∑ x : Fin n → Fin dI, Q n x *
                ((∑ R : Fin (r n) → Bool,
                  (if ((enc n R x).length : ℝ)
                      > (n : ℝ) * (constrainedMutualInfo dI dO N q + ε)
                    then (1 : ℝ) else 0)) / (2 : ℝ) ^ (r n)))
            Filter.atTop (nhds 0)

end Audit.A3825s8
