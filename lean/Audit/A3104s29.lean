import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s29

def polyDegLT (F : Type) [Field F] (k : ℕ) (f : Polynomial F) : Prop :=
  f.degree < (k : WithBot ℕ)

def GRSset (F : Type) [Field F] (n k : ℕ) (γ w : Fin n → F) : Set (Fin n → F) :=
  {v | ∃ f : Polynomial F, polyDegLT F k f ∧ ∀ i, v i = γ i * Polynomial.eval (w i) f}

def GRScode (F : Type) [Field F] (n k : ℕ) (γ w : Fin n → F) : Submodule F (Fin n → F) :=
  Submodule.span F (GRSset F n k γ w)

def hermFun (q : ℕ) (F : Type) [Field F] (n : ℕ) (w : Fin n → F) : (Fin n → F) →ₗ[F] F :=
  ∑ i, (LinearMap.proj i).smulRight ((w i) ^ q)

def hermDual (q : ℕ) (F : Type) [Field F] (n : ℕ) (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  ⨅ w ∈ C, LinearMap.ker (hermFun q F n w)

noncomputable def wtVec (F : Type) [Field F] (n : ℕ) (v : Fin n → F) : ℕ :=
  {i | v i ≠ 0}.ncard

noncomputable def minDist (F : Type) [Field F] (n : ℕ) (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {t | ∃ v ∈ C, v ≠ 0 ∧ t = wtVec F n v}

def hermDualContainingGRS (q : ℕ) (F : Type) [Field F] [Fintype F] (n k : ℕ) : Prop :=
  ∃ γ w : Fin n → F,
    (∀ i, γ i ≠ 0) ∧
    Function.Injective w ∧
    Module.finrank F (GRScode F n k γ w) = k ∧
    minDist F n (GRScode F n k γ w) = n - k + 1 ∧
    hermDual q F n (GRScode F n k γ w) ≤ GRScode F n k γ w

def claim_1 : Prop :=
  ∀ q : ℕ, 2 < q →
    (∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ q = p ^ r) →
    ∀ F : Type, ∀ _ : Field F, ∀ _ : Fintype F, Fintype.card F = q ^ 2 →
      (∀ m r n k : ℕ,
        r * m ≤ n ∧ n ≤ r * m + 1 ∧ m ∣ q ^ 2 - 1 ∧ r ≤ (q ^ 2 - 1) / m ∧
        1 ≤ k ∧ (k : ℚ) ≤ ((m : ℚ) - 1) / ((q : ℚ) + 1) →
        hermDualContainingGRS q F n k) ∧
      (∀ a m n k : ℕ,
        q = 2 * a * m + 1 ∧ a * n = q ^ 2 - 1 ∧
        n - (a + 1) * m ≤ k ∧ k ≤ n - 1 →
        hermDualContainingGRS q F n k) ∧
      (∀ a m n k : ℕ,
        q = 2 * a * m - 1 ∧ 2 * a * (n + q - 1) = q ^ 2 - 1 ∧
        n - (a + 1) * m + 3 ≤ k ∧ k ≤ n - 1 →
        hermDualContainingGRS q F n k)

end Audit.A3104s29
