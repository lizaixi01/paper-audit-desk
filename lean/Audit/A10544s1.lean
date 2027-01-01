import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10544s1

abbrev Points (K : Type) (A : Finset K) := {α : K // α ∈ A}

def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

def encodeEval {K : Type} [Field K] (g : Polynomial K) (r t : ℕ)
    (a : Fin r → Fin t → K) (α : K) : K :=
  ∑ i : Fin r,
    (∑ j : Fin t, a i j * (Polynomial.eval α g) ^ (j : ℕ)) * α ^ (i : ℕ)

def GoodPolynomial (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (A : Finset K) (r : ℕ) (g : Polynomial K) : Prop :=
  Polynomial.natDegree g = r + 1 ∧
    ∃ block : Points K A → Fin (A.card / (r + 1)),
      (∀ i : Fin (A.card / (r + 1)),
        (Finset.univ.filter (fun α : Points K A => block α = i)).card = r + 1) ∧
      (∀ α β : Points K A,
        block α = block β → Polynomial.eval α.1 g = Polynomial.eval β.1 g)

def hammingWeight {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {A : Finset K} (x : Points K A → K) : ℕ :=
  (Finset.univ.filter (fun α : Points K A => x α ≠ 0)).card

def HasLocality {K : Type} [Field K] [DecidableEq K] {A : Finset K}
    (r : ℕ) (C : Submodule K (Points K A → K)) : Prop :=
  ∀ α : Points K A,
    ∃ I : Finset (Points K A),
      α ∉ I ∧ I.card ≤ r ∧
        ∀ x ∈ C, ∀ y ∈ C,
          (∀ β ∈ I, x β = y β) → x α = y α

def HasMinDistance {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {A : Finset K} (C : Submodule K (Points K A → K)) (d : ℕ) : Prop :=
  (∀ x ∈ C, x ≠ 0 → d ≤ hammingWeight x) ∧
    ∃ x ∈ C, x ≠ 0 ∧ hammingWeight x = d

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (n k r : ℕ) (A : Finset K) (g : Polynomial K),
      1 ≤ r →
      r ≤ k →
      k ≤ n →
      r ∣ k →
      r + 1 ∣ n →
      n ≤ Fintype.card K →
      A.card = n →
      GoodPolynomial K A r g →
      let t : ℕ := k / r
      let C : Submodule K (Points K A → K) :=
        Submodule.span K
          (Set.range (fun a : Fin r → Fin t → K =>
            fun α : Points K A => encodeEval g r t a α.1))
      Module.finrank K C = k ∧
        Nat.card {x : Points K A → K // x ∈ C} = (Fintype.card K) ^ k ∧
        HasLocality r C ∧
        HasMinDistance C (n - k - ceilDivNat k r + 2)

end Audit.A10544s1
