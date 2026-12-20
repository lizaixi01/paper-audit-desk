import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4061s28

noncomputable def fittedValue {n : ℕ} (X : Fin n → Fin 2 → ℝ)
    (b : Fin 2 → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin 2, X i j * b j

noncomputable def transposeTimes {n : ℕ} (X : Fin n → Fin 2 → ℝ)
    (v : Fin n → ℝ) : Fin 2 → ℝ :=
  fun j => ∑ i : Fin n, X i j * v i

noncomputable def currentCorrelations {n : ℕ} (X : Fin n → Fin 2 → ℝ)
    (y μ : Fin n → ℝ) : Fin 2 → ℝ :=
  transposeTimes X (fun i => y i - μ i)

def isProjectionOntoColumns {n : ℕ} (X : Fin n → Fin 2 → ℝ)
    (y p : Fin n → ℝ) : Prop :=
  (∃ b : Fin 2 → ℝ, p = fittedValue X b) ∧
  ∀ b : Fin 2 → ℝ, (∑ i : Fin n, (y i - p i) ^ 2) ≤
    ∑ i : Fin n, (y i - fittedValue X b i) ^ 2

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Fin n → Fin 2 → ℝ) (y y₂ : Fin n → ℝ) (β : Fin 2 → ℝ),
    (∑ i : Fin n, y i) = 0 →
    (∀ j : Fin 2, (∑ i : Fin n, X i j) = 0) →
    (∀ j : Fin 2, (∑ i : Fin n, X i j ^ 2) = 1) →
    isProjectionOntoColumns X y y₂ →
    let μ := fittedValue X β
    currentCorrelations X y μ = transposeTimes X (fun i => y i - μ i) ∧
    transposeTimes X (fun i => y i - μ i) = transposeTimes X (fun i => y₂ i - μ i)

end Audit.A4061s28
