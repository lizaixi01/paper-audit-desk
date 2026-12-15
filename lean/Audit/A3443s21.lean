import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s21

noncomputable def codewordWeight (Fq Fr : Type) [Field Fq] [Fintype Fq] [Field Fr]
    [Fintype Fr] [Algebra Fq Fr] (θ : Fr) (n : ℕ) (β : Fr) : ℕ :=
  Set.ncard {i : Fin n | (Algebra.trace Fq Fr) (β * θ ^ (i : ℕ)) ≠ 0}

noncomputable def claim_1 : Prop :=
  ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [Field Fr] [Fintype Fr] [Algebra Fq Fr]
    (p s m N : ℕ), Nat.Prime p → 0 < s → 0 < m →
    Fintype.card Fq = p ^ s → Fintype.card Fr = (p ^ s) ^ m →
    N ∣ Fintype.card Fr - 1 →
    Nat.gcd ((Fintype.card Fr - 1) / (Fintype.card Fq - 1)) N = 4 →
    let q := Fintype.card Fq
    let r := Fintype.card Fr
    let n := (r - 1) / N
    let sq : ℝ := Real.sqrt (r : ℝ)
    let r14 : ℝ := Real.sqrt sq
    let cf : ℝ := (q - 1 : ℝ) / (N * q)
    ∀ α : Fr, (∀ b : Fr, b ≠ 0 → ∃ k : ℕ, α ^ k = b) →
    ∀ θ : Fr, θ = α ^ N →
    let f : Fr → (Fin n → Fq) :=
      fun β => fun i => Algebra.trace Fq Fr (β * θ ^ (i : ℕ))
    Function.Injective f ∧
      Module.finrank Fq (Submodule.span Fq (Set.range f)) = m ∧
      ((p % 4 = 1) →
        ∀ u1 v1 : ℤ,
          (q : ℤ) ^ (m / 2) = u1 ^ 2 + 4 * v1 ^ 2 →
          u1 % 4 = 1 →
          Nat.gcd u1.natAbs p = 1 →
          Set.ncard {β : Fr | (codewordWeight Fq Fr θ n β : ℝ) =
            cf * ((r : ℝ) + sq + 2 * (u1 : ℝ) * r14)} = (r - 1) / 4 ∧
          Set.ncard {β : Fr | (codewordWeight Fq Fr θ n β : ℝ) =
            cf * ((r : ℝ) + sq - 2 * (u1 : ℝ) * r14)} = (r - 1) / 4 ∧
          Set.ncard {β : Fr | (codewordWeight Fq Fr θ n β : ℝ) =
            cf * ((r : ℝ) - sq + 4 * (v1 : ℝ) * r14)} = (r - 1) / 4 ∧
          Set.ncard {β : Fr | (codewordWeight Fq Fr θ n β : ℝ) =
            cf * ((r : ℝ) - sq - 4 * (v1 : ℝ) * r14)} = (r - 1) / 4) ∧
      ((p % 4 = 3) →
        Set.ncard {β : Fr | (codewordWeight Fq Fr θ n β : ℝ) =
          cf * ((r : ℝ) - sq)} = 3 * (r - 1) / 4 ∧
        Set.ncard {β : Fr | (codewordWeight Fq Fr θ n β : ℝ) =
          cf * ((r : ℝ) + 3 * sq)} = (r - 1) / 4)

end Audit.A3443s21
