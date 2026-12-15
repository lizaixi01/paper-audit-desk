import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3825s8

open BigOperators Filter

noncomputable def shannonH {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  ∑ x, (if p x = 0 then 0 else -(p x) * Real.log (p x) / Real.log 2)

noncomputable def mutualInfo {dI dO : ℕ} (N : Fin dO → Fin dI → ℝ) (q : Fin dI → ℝ) : ℝ :=
  shannonH (fun y => ∑ x, q x * N y x) - ∑ x, q x * shannonH (fun y => N y x)

noncomputable def powN {dI dO : ℕ} (N : Fin dO → Fin dI → ℝ) (n : ℕ)
    (y : Fin n → Fin dO) (x : Fin n → Fin dI) : ℝ := ∏ i, N (y i) (x i)

noncomputable def powq {d : ℕ} (q : Fin d → ℝ) (n : ℕ) (x : Fin n → Fin d) : ℝ :=
  ∏ i, q (x i)

def IsDist {d : ℕ} (q : Fin d → ℝ) : Prop := (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1

def IsStoch {dI dO : ℕ} (N : Fin dO → Fin dI → ℝ) : Prop :=
  ∀ x, IsDist (fun y => N y x)

def Protocol (dI dO n : ℕ) : Type :=
  (k : ℕ) × ((Fin k → (Fin n → Fin dI) → (Fin n → Fin dO)) ×
             (Fin k → (Fin n → Fin dI) → ℕ))

def claim_1 : Prop :=
  ∀ (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ) (q : Fin dI → ℝ),
    IsStoch N → IsDist q →
    ∃ (P : (n : ℕ) → Protocol dI dO n),
      (∀ n, 0 < (P n).1) ∧
      (∀ (n : ℕ) (x : Fin n → Fin dI) (y : Fin n → Fin dO),
          ∑ r : Fin (P n).1,
            Set.indicator {r : Fin (P n).1 | ((P n).2.1) r x = y} (fun _ => (1:ℝ)) r
          = ((P n).1 : ℝ) * powN N n y x) ∧
      (∀ ε > 0,
          Filter.Tendsto
            (fun n => ((P n).1 : ℝ)⁻¹ *
              ∑ x : Fin n → Fin dI, powq q n x *
                ∑ r : Fin (P n).1,
                  Set.indicator
                    {r : Fin (P n).1 |
                      ((P n).2.2 r x : ℝ) > (n:ℝ) * (mutualInfo N q + ε)}
                    (fun _ => (1:ℝ)) r)
            Filter.atTop (nhds 0))

end Audit.A3825s8
