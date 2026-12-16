import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s5

noncomputable def frobeniusEulerNumber (n : ℕ) (u : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (1 - u) / (Complex.exp t - u)) 0

def listProduct : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * listProduct xs

def printedMultinomialDenominator : List ℕ → ℕ
  | [] => 1
  | [x] => x.factorial.factorial
  | x :: xs => x.factorial * printedMultinomialDenominator xs

def positiveCompositions : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | m + 1, total =>
      (List.range total).flatMap fun i =>
        (positiveCompositions m (total - (i + 1))).map fun xs => (i + 1) :: xs

def weakCompositions : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | m + 1, total =>
      (List.range (total + 1)).flatMap fun i =>
        (weakCompositions m (total - i)).map fun xs => i :: xs

noncomputable def productFrobeniusEuler : List ℕ → ℂ → ℂ
  | [], _ => 1
  | x :: xs, u => frobeniusEulerNumber x u * productFrobeniusEuler xs u

noncomputable def convolutionTerm (n : ℕ) (u : ℂ) (parts : List ℕ) : ℂ :=
  ((n.factorial : ℂ) / (printedMultinomialDenominator parts : ℂ)) *
    productFrobeniusEuler parts u

noncomputable def claim_1 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, N > 0 → ∀ n : ℕ,
    ((weakCompositions N n).map fun parts => convolutionTerm n u parts).sum =
      (N : ℂ) * (((1 - u) / u) ^ (N - 1)) *
        ∑ k ∈ Finset.range N,
          ((1 / ((k + 1).factorial : ℂ)) *
            ((positiveCompositions (k + 1) N).map fun parts =>
              frobeniusEulerNumber (n + k) u / (listProduct parts : ℂ)).sum)

end Audit.A2515s5
