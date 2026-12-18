import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s30

abbrev Dom (d : ℕ) := (Fin d → Bool) × Fin d × Bool

def dotParity {d : ℕ} (r x : Fin d → Bool) : Bool :=
  decide ((((Finset.univ : Finset (Fin d)).filter (fun j => r j && x j)).card % 2) = 1)

def maskedParity {d : ℕ} (r : Fin d → Bool) (a : Bool) (u : Dom d) : Bool :=
  if u.2.2 then r u.2.1 else (dotParity r u.1) != a

noncomputable def queryMean {d : ℕ} (g : Dom d → Bool) : ℝ :=
  (∑ u : Dom d, if g u then (-1 : ℝ) else (1 : ℝ)) /
    (Fintype.card (Dom d) : ℝ)

noncomputable def hypError {d : ℕ} (h c : Dom d → Bool) : ℝ :=
  (∑ u : Dom d, if h u = c u then (0 : ℝ) else (1 : ℝ)) /
    (Fintype.card (Dom d) : ℝ)

structure SQQuery (d : ℕ) where
  g : Dom d → Bool
  tau : ℝ
  tau_pos : 0 < tau
  tau_lt_one : tau < 1

def AnswerOK {d : ℕ} (q : SQQuery d) (v : ℝ) : Prop :=
  |v - queryMean q.g| ≤ q.tau

def HasNonadaptiveWeakSQAt (d B : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ B ∧
    ∃ q : Fin m → SQQuery d,
      (∀ j : Fin m, (1 : ℝ) / ((B : ℝ) + 1) ≤ (q j).tau) ∧
      ∃ out : (Fin m → ℝ) → (Dom d → Bool),
        ∀ v : Fin m → ℝ,
          (∀ j : Fin m, AnswerOK (q j) (v j)) →
            ∀ (r : Fin d → Bool) (a : Bool),
              hypError (out v) (maskedParity r a) = (1 : ℝ) / 4

def NonadaptiveWeakSQLearner : Prop :=
  ∃ C k : ℕ, 0 < C ∧
    ∀ d : ℕ, 1 ≤ d →
      HasNonadaptiveWeakSQAt d (C * (d + 1) ^ k)

def claim_1 : Prop := NonadaptiveWeakSQLearner

end Audit.A3766s30
