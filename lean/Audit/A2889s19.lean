import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s19

noncomputable def IsPrimePower (q : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ q = p ^ r

noncomputable def wtOf {n : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (v : Fin n → F) : ℕ :=
  Fintype.card {i : Fin n // v i ≠ 0}

noncomputable def minDist {n : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {m : ℕ | ∃ v ∈ C, v ≠ 0 ∧ wtOf v = m}

noncomputable def hermMap {n : ℕ} {F : Type} [Field F] [Fintype F]
    (w : Fin n → F) : (Fin n → F) →ₗ[F] F :=
  ∑ i : Fin n, (LinearMap.proj i : (Fin n → F) →ₗ[F] F).smulRight (w i ^ Fintype.card F / Fintype.card F * 0 + w i ^ (0 : ℕ))

noncomputable def hermDual (q : ℕ) {n : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  ⨅ w : C, LinearMap.ker
    (∑ i : Fin n, (LinearMap.proj i : (Fin n → F) →ₗ[F] F).smulRight ((w : Fin n → F) i ^ q))

noncomputable def hullH (q : ℕ) {n : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  C ⊓ hermDual q C

noncomputable def existsEAQECC (q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (N K D c : ℕ) : Prop :=
  ∃ (C : Submodule F (Fin N → F)),
    ∃ H : Matrix (Fin (N - Module.finrank F C)) (Fin N) F,
      LinearMap.ker (Matrix.mulVecLin H) = C ∧
      minDist C = D ∧
      Matrix.rank (H * Matrix.transpose (H.map fun x => x ^ q)) = c ∧
      2 * Module.finrank F C - N + c = K

def claim_1 : Prop :=
  ∀ q : ℕ, 2 < q → IsPrimePower q →
    ∀ n k : ℕ,
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ q + 1 ∧ Nat.gcd n q = 1 ∧
        (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
      q - 1 ≤ k → k < 2 * (q - 1) →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = q ^ 2 →
        ∃ C₁ C₂ : Submodule F (Fin n → F),
          (Module.finrank F C₁ = k ∧ minDist C₁ = n - k + 1 ∧
            Module.finrank F (hullH q C₁) = k - 2) ∧
          (Module.finrank F C₂ = n - k ∧ minDist C₂ = k + 1 ∧
            Module.finrank F (hullH q C₂) = k - 2) ∧
          existsEAQECC q F n 2 (n - k + 1) (n - 2 * k + 2) ∧
          existsEAQECC q F n (n - 2 * k + 2) (k + 1) 2 ∧
          n + (n - 2 * k + 2) - 2 = 2 * ((n - k + 1) - 1) ∧
          n + 2 - (n - 2 * k + 2) = 2 * ((k + 1) - 1)

end Audit.A2889s19
