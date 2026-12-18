import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s12

open Finset
open scoped Classical

noncomputable def mean {n : ℕ} (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ A : Finset (Fin n), f A) / (2 : ℝ)^n

noncomputable def firstLevel {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  (∑ A : Finset (Fin n), f A * (if i ∈ A then -1 else 1)) / (2 : ℝ)^n

noncomputable def transitions {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n)
    (a b : ℝ) : Finset (Finset (Fin n)) :=
  univ.filter (fun S => i ∉ S ∧ f S = a ∧ f (insert i S) = b)

noncomputable def orientedInfluence {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) (a b : ℝ) : ℝ :=
  2 * ((transitions f i a b).card : ℝ) / (2 : ℝ)^n

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ f : Finset (Fin n) → ℝ,
    (∀ A, f A = -1 ∨ f A = 1) →
    mean f = 1 - 2 * ((univ.filter (fun A => f A = -1)).card : ℝ) / (2 : ℝ)^n ∧
    ∀ i : Fin n, firstLevel f i = orientedInfluence f i (-1) 1 - orientedInfluence f i 1 (-1)

end Audit.A4346s12
