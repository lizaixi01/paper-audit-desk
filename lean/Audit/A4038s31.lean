import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s31

open scoped BigOperators

abbrev Observation (n : ℕ) := Fin n → ℝ
abbrev Predictors (n m : ℕ) := Fin m → Observation n

def innerSum {n : ℕ} (u v : Observation n) : ℝ :=
  ∑ i, u i * v i

def fitted {n m : ℕ} (X : Predictors n m) (β : Observation m) : Observation n :=
  fun i => ∑ j, β j * X j i

def signedColumns {n m : ℕ} (X : Predictors n m) (s : Observation m) : Predictors n m :=
  fun j i => s j * X j i

def direction {n m : ℕ} (X : Predictors n m) (s z : Observation m) (a : ℝ) : Observation n :=
  fitted (signedColumns X s) (fun j => a * z j)

def along {n : ℕ} (μ : Observation n) (γ : ℝ) (u : Observation n) : Observation n :=
  fun i => μ i + γ * u i

def correlation {n m : ℕ} (X : Predictors n m) (y μ : Observation n) (j : Fin m) : ℝ :=
  innerSum (X j) (y - μ)

def standardized {n m : ℕ} (X : Predictors n m) : Prop :=
  (∀ j, (∑ i, X j i) = 0 ∧ innerSum (X j) (X j) = 1) ∧
    (∀ β, fitted X β = 0 → β = 0)

def active {n m : ℕ} (X : Predictors n m) (y μ : Observation n) (J : Finset (Fin m))
    (s z : Observation m) (c a : ℝ) : Prop :=
  0 < c ∧ J.Nonempty ∧ 0 < a ∧
    (∀ j ∈ J, correlation X y μ j = s j * c) ∧
    (∀ j, j ∉ J → |correlation X y μ j| < c) ∧
    (∀ j ∈ J, s j = 1 ∨ s j = -1) ∧
    (∀ j, j ∉ J → z j = 0) ∧
    (∀ j ∈ J, innerSum (signedColumns X s j) (fitted (signedColumns X s) z) = 1) ∧
    a ^ 2 * (∑ j, z j) = 1

def meetingTimes {n m : ℕ} (X : Predictors n m) (y μ u : Observation n)
    (J : Finset (Fin m)) (c a : ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ j, j ∉ J ∧
    (t * (a - innerSum (X j) u) = c - correlation X y μ j ∨
     t * (a + innerSum (X j) u) = c + correlation X y μ j)}

def chosenStep {n m : ℕ} (X : Predictors n m) (y μ u : Observation n)
    (J : Finset (Fin m)) (c a γ : ℝ) : Prop :=
  (J ≠ Finset.univ ∧ IsLeast (meetingTimes X y μ u J c a) γ) ∨
    (J = Finset.univ ∧ γ = c / a)

inductive Reached {n m : ℕ} (X : Predictors n m) (y : Observation n) :
    ℕ → Observation n → Prop
  | zero : Reached X y 0 0
  | advance {j : ℕ} {μ : Observation n} {J : Finset (Fin m)} {s z : Observation m}
      {c a γ : ℝ} (before : Reached X y j μ) (atKnot : active X y μ J s z c a)
      (step : chosenStep X y μ (direction X s z a) J c a γ) :
      Reached X y (j + 1) (along μ γ (direction X s z a))



def earliestJoin {n m : ℕ} (X : Predictors n m) (y μ u : Observation n)
    (J : Finset (Fin m)) (γ : ℝ) : Prop :=
  IsLeast {t : ℝ | 0 < t ∧ ∃ j, j ∉ J ∧
    ∀ l, |correlation X y (along μ t u) l| ≤ |correlation X y (along μ t u) j|} γ

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Predictors n m) (y : Observation n),
    standardized X → (∑ i, y i) = 0 →
    ∀ (k : ℕ) (μ : Observation n) (J : Finset (Fin m)) (s z : Observation m)
      (c a γ : ℝ),
      Reached X y k μ → active X y μ J s z c a → J ≠ Finset.univ →
      let u := direction X s z a
      chosenStep X y μ u J c a γ →
        (∀ j, j ∉ J → ∀ σ : ℝ, |σ| = 1 → a - σ * innerSum (X j) u ≠ 0 →
          let t := (c - σ * correlation X y μ j)/(a - σ * innerSum (X j) u)
          σ * correlation X y (along μ t u) j = c - t*a) ∧
        earliestJoin X y μ u J γ ∧
        (∀ l, |correlation X y (along μ γ u) l| ≤ c - γ*a) ∧
        (∃ l, |correlation X y (along μ γ u) l| = c - γ*a) ∧
        ∀ j, j ∉ J →
          (γ * (a-innerSum (X j) u) = c - correlation X y μ j ∨
           γ * (a+innerSum (X j) u) = c + correlation X y μ j) →
          ∀ l, |correlation X y (along μ γ u) l| = c - γ*a ↔ l ∈ insert j J

end Audit.A4038s31
