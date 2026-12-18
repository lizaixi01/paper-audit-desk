import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s12

private noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) *
    ∑ x : Fin n → Bool,
      f x * (∏ i ∈ S, if x i then (-1 : ℝ) else 1)

private noncomputable def posInf {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  letI := Classical.decPred (fun x : Fin n → Bool => x i = false ∧ f x = 1 ∧ f (Function.update x i true) = -1)
  (((Finset.univ : Finset (Fin n → Bool)).filter
    (fun x => x i = false ∧ f x = 1 ∧ f (Function.update x i true) = -1)).card : ℝ) /
    ((2 : ℝ) ^ (n - 1))

private noncomputable def negInf {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  letI := Classical.decPred (fun x : Fin n → Bool => x i = false ∧ f x = -1 ∧ f (Function.update x i true) = 1)
  (((Finset.univ : Finset (Fin n → Bool)).filter
    (fun x => x i = false ∧ f x = -1 ∧ f (Function.update x i true) = 1)).card : ℝ) /
    ((2 : ℝ) ^ (n - 1))

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (f : (Fin n → Bool) → ℝ),
      (∀ x : Fin n → Bool, f x = 1 ∨ f x = -1) →
      (letI := Classical.decPred (fun x : Fin n → Bool => f x = -1)
       fourierCoeff f ∅ =
         1 - (2 : ℝ) ^ (1 - (n : ℤ)) *
           (((Finset.univ : Finset (Fin n → Bool)).filter (fun x => f x = -1)).card : ℝ)) ∧
      (∀ i : Fin n, fourierCoeff f {i} = posInf f i - negInf f i)

end Audit.A4346s12
