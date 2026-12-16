import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s8

def weightVec {F : Type} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

noncomputable def hasParameters {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧
  (∀ v : Fin n → F, v ∈ C → v ≠ 0 → d ≤ weightVec v) ∧
  (∃ v : Fin n → F, v ∈ C ∧ v ≠ 0 ∧ weightVec v = d)

noncomputable def polyVecLin {F : Type} [Field F] (n : ℕ) : (Fin n → F) →ₗ[F] Polynomial F :=
  ∑ i : Fin n, (LinearMap.proj i).smulRight (Polynomial.X ^ i.val)

noncomputable def codeModLin {F : Type} [Field F] (g : Polynomial F) (n : ℕ) :
    (Fin n → F) →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun i =>
    ((Polynomial.lcoeff F i.val) + (Polynomial.lcoeff F (i.val + n))).comp
      ((Algebra.lmul F (Polynomial F) g).comp (polyVecLin n))

noncomputable def bchGenerator {F K : Type} [Field F] [Field K] [Algebra F K]
    (α : K) (δ : ℕ) : Polynomial F :=
  ∏ i ∈ Finset.Icc 1 (δ - 1), minpoly F (α ^ i)

noncomputable def bchCode {F K : Type} [Field F] [Field K] [Algebra F K]
    (α : K) (δ n : ℕ) : Submodule F (Fin n → F) :=
  LinearMap.range (codeModLin (bchGenerator α δ) n)

def deltaTwo (q m : ℕ) : ℕ :=
  (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)

noncomputable def claim_1 : Prop :=
  ∀ (p e m q : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K],
    p.Prime → 0 < e → q = p ^ e → 1 < m →
    Fintype.card F = q → Fintype.card K = q ^ m →
    2 ≤ deltaTwo q m → deltaTwo q m < q ^ m - 1 →
    ∀ α : K, (∀ x : K, x ≠ 0 → ∃ i : ℕ, α ^ i = x) →
      ∃ d : ℕ,
        hasParameters (@bchCode F K _ _ _ α (deltaTwo q m) (q ^ m - 1))
          (if Odd m then 2 * m + 1 else 3 * m / 2 + 1) d ∧
        deltaTwo q m ≤ d ∧
        (Nat.Prime q → d = deltaTwo q m)

end Audit.A3424s8
