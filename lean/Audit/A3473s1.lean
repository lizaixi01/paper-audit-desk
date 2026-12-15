import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s1

def IsPrimitiveAdditiveCharacter (Fp : Type) [Field Fp] [Fintype Fp] (χ : Fp → ℂ) : Prop :=
  (∀ a b : Fp, χ (a + b) = χ a * χ b) ∧
  (∀ a : Fp, a ≠ 0 → χ a ≠ 1)

def IsQuadraticCharacter (F : Type) [Field F] [Fintype F] (η : Fˣ → ℂ) : Prop :=
  η 1 = 1 ∧
  (∀ a b : Fˣ, η (a * b) = η a * η b) ∧
  (∀ a : Fˣ, IsSquare (a : F) → η a = 1) ∧
  (∀ a : Fˣ, ¬ IsSquare (a : F) → η a = -1)

def IsQuadraticFormData (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] (f : K → F) (r : ℕ) (Δ : Fˣ) : Prop :=
  (Nat.card {x : K // ∀ z : K, f (x + z) - f x - f z = 0} * (Nat.card F) ^ r = Nat.card K) ∧
  (∃ (e : K ≃ₗ[F] (Fin (Module.finrank F K) → F))
      (d : Fin (Module.finrank F K) → F),
      (∀ x : K, f x = ∑ i, d i * (e x i) ^ 2) ∧
      (∀ i, i.val < r → d i ≠ 0) ∧
      (∀ i, r ≤ i.val → d i = 0) ∧
      ((Δ : F) = ∏ i ∈ Finset.filter (fun i => i.val < r) Finset.univ, d i))

def claim_1 : Prop :=
  ∀ (p e m k s : ℕ),
    p.Prime →
    Odd p →
    0 < m →
    0 < k →
    e = Nat.gcd m k →
    m = e * s →
    Odd s →
    3 ≤ s →
    ∀ (Fp F K : Type) [Field Fp] [Fintype Fp] [CharP Fp p]
      [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] [Algebra Fp F],
      Fintype.card Fp = p →
      Fintype.card F = p ^ e →
      Fintype.card K = (p ^ e) ^ s →
      Module.finrank F K = s →
      ∀ (tr : F → Fp),
        (∀ x y : F, tr (x + y) = tr x + tr y) →
        ∀ (χ : Fp → ℂ),
          IsPrimitiveAdditiveCharacter Fp χ →
          ∀ (η : Fˣ → ℂ),
            IsQuadraticCharacter F η →
            ∀ (f : K → F) (r : ℕ) (Δ : Fˣ),
              IsQuadraticFormData F K f r Δ →
              (((p ^ e) % 4 = 1 →
                (∑ x : K, χ (tr (f x))) =
                  η Δ * Complex.ofReal (((p ^ e : ℝ)) ^ ((s : ℝ) - (r : ℝ) / 2))) ∧
              ((p ^ e) % 4 = 3 →
                (∑ x : K, χ (tr (f x))) =
                  η Δ * (Complex.I ^ r) *
                    Complex.ofReal (((p ^ e : ℝ)) ^ ((s : ℝ) - (r : ℝ) / 2))))

end Audit.A3473s1
