import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s12

noncomputable def weightOf {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def bchGenPoly (F : Type*) [Field F] [DecidableEq F] (K : Type*) [Field K] [DecidableEq K] [Algebra F K] (α : K) (δ : ℕ) : Polynomial F :=
  Finset.lcm (Finset.Icc 1 (δ - 1)) (fun i => minpoly F (α ^ i))

noncomputable def bchGenPolyTilde (F : Type*) [Field F] [DecidableEq F] (K : Type*) [Field K] [DecidableEq K] [Algebra F K] (α : K) (δ : ℕ) : Polynomial F :=
  (Polynomial.X - 1) * bchGenPoly F K α δ

noncomputable def codeOfGen (F : Type*) [Field F] [DecidableEq F] (n : ℕ) (g : Polynomial F) : Submodule F (Fin n → F) :=
  Submodule.span F {v : Fin n → F | ∃ f : Polynomial F, f.natDegree < n ∧ ∀ i : Fin n, v i = (g * f).coeff i.val}

noncomputable def bchCode (F : Type*) [Field F] [DecidableEq F] (K : Type*) [Field K] [DecidableEq K] [Algebra F K] (q m δ : ℕ) (α : K) : Submodule F (Fin (q ^ m - 1) → F) :=
  codeOfGen F (q ^ m - 1) (bchGenPoly F K α δ)

noncomputable def bchCodeTilde (F : Type*) [Field F] [DecidableEq F] (K : Type*) [Field K] [DecidableEq K] [Algebra F K] (q m δ : ℕ) (α : K) : Submodule F (Fin (q ^ m - 1) → F) :=
  codeOfGen F (q ^ m - 1) (bchGenPolyTilde F K α δ)

noncomputable def minDist (F : Type*) [Field F] [DecidableEq F] (n : ℕ) (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {w : ℕ | ∃ v ∈ C, v ≠ 0 ∧ w = weightOf v}

def claim_1 : Prop :=
  ∀ (p q : ℕ), Nat.Prime p → (∃ r : ℕ, q = p ^ r) → q > 2 →
  ∀ (F K : Type*) [Field F] [DecidableEq F] [Field K] [DecidableEq K] [Algebra F K] [Fintype F] [Fintype K],
  Fintype.card F = q → Fintype.card K = q ^ 3 →
  ∀ (α : K), orderOf α = q ^ 3 - 1 →
  Module.rank F (bchCodeTilde F K q 3 (q ^ 3 - q ^ 2 - q - 2) α) = 7 ∧
  minDist F (q ^ 3 - 1) (bchCodeTilde F K q 3 (q ^ 3 - q ^ 2 - q - 2) α) ≥ q ^ 3 - q ^ 2 - q - 1 ∧
  Module.rank F (bchCode F K q 3 (q ^ 3 - q ^ 2 - q - 2) α) = 8 ∧
  minDist F (q ^ 3 - 1) (bchCode F K q 3 (q ^ 3 - q ^ 2 - q - 2) α) ≥ q ^ 3 - q ^ 2 - q - 2

end Audit.A3424s12
