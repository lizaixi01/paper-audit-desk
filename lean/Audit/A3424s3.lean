import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s3

noncomputable def bchGen (q m δ : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E]
    (α : E) : Polynomial F :=
  letI : DecidableEq F := Classical.decEq F
  (Finset.Ico 1 δ).lcm (fun i => minpoly F (α ^ i))

noncomputable def bchGenTilde (q m δ : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E]
    (α : E) : Polynomial F :=
  (Polynomial.X - 1) * bchGen q m δ F E α

noncomputable def cyclicCodeOfGen (F : Type) [Field F] (n : ℕ) (g : Polynomial F) :
    Submodule F (Fin n → F) :=
  Submodule.span F {v | ∃ a : Polynomial F, (g * a).natDegree < n ∧
    ∀ i : Fin n, v i = (g * a).coeff i.val}

noncomputable def hammingWt (F : Type) [Field F] (n : ℕ) (v : Fin n → F) : ℕ :=
  letI : DecidableEq F := Classical.decEq F
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def minDist (F : Type) [Field F] (n : ℕ) (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {w | ∃ v : Fin n → F, v ∈ C ∧ v ≠ 0 ∧ w = hammingWt F n v}

def griesmerSum (q d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (d + q ^ i - 1) / q ^ i

def claim_1 : Prop :=
  ∀ (p r m : ℕ), Nat.Prime p → 0 < r → 1 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ r →
      ∀ (E : Type) [Field E] [Fintype E] [Algebra F E],
        Fintype.card E = (p ^ r) ^ m →
        ∀ α : E, IsPrimitiveRoot α ((p ^ r) ^ m - 1) →
          let q := p ^ r
          let n := q ^ m - 1
          let δ₁ := (q - 1) * q ^ (m - 1) - 1
          let Ct := cyclicCodeOfGen F n (bchGenTilde q m δ₁ F E α)
          let C := cyclicCodeOfGen F n (bchGen q m δ₁ F E α)
          Module.finrank F Ct = m ∧ minDist F n Ct = δ₁ + 1 ∧
            n = griesmerSum q (δ₁ + 1) m ∧
            Module.finrank F C = m + 1 ∧ minDist F n C = δ₁ ∧
            n = griesmerSum q δ₁ (m + 1)

end Audit.A3424s3
