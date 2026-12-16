import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s9

open Polynomial

noncomputable def coeffVec {F : Type*} [Field F] (n : ℕ) (p : F[X]) : Fin n → F :=
  fun i => p.coeff i.val

noncomputable def rsGen {F : Type*} [Field F] (r : ℕ) (α : F) : F[X] :=
  ∏ i ∈ Finset.Icc 1 (r - 1), (X - C (α ^ i))

noncomputable def rsCodeR {F : Type*} [Field F] [Fintype F] (n r : ℕ) (α : F) :
    Submodule F (Fin n → F) :=
  Submodule.span F
    {v : Fin n → F | ∃ t : ℕ, t < n - (r - 1) ∧ v = coeffVec n (X ^ t * rsGen r α)}

noncomputable def rsCodeDim {F : Type*} [Field F] [Fintype F] (n k : ℕ) (α : F) :
    Submodule F (Fin n → F) :=
  rsCodeR n (n - k + 1) α

noncomputable def euclideanDual {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v : Fin n → F | ∀ w ∈ C, ∑ i, v i * w i = 0}
  add_mem' := by
    intro a b ha hb w hw
    have ha' := ha w hw
    have hb' := hb w hw
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by
    intro w hw
    simp
  smul_mem' := by
    intro c a ha w hw
    have ha' := ha w hw
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ha', mul_zero]

noncomputable def definingSet {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (α : F) : Set ℕ :=
  {i : ℕ | i < n ∧ ∀ v ∈ C, ∑ j : Fin n, v j * (α ^ i) ^ j.val = 0}

noncomputable def hammingWeight {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def EAQECC (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k d c : ℕ) : Prop :=
  ∃ enc : (Fin k → F) →ₗ[F] (Fin n → F) × (Fin c → F),
    Function.Injective enc ∧
    (∀ v : Fin k → F, v ≠ 0 → d ≤ hammingWeight (enc v).1) ∧
    k ≤ n ∧ c ≤ n

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (α : F) (k r : ℕ),
    let q : ℕ := Fintype.card F
    let n : ℕ := q - 1
    let C : Submodule F (Fin n → F) := rsCodeR n r α
    let ell : ℕ := Module.finrank F C - Module.finrank F (euclideanDual C)
    3 < q →
    IsPrimePow q →
    orderOf α = q - 1 →
    1 ≤ r →
    r ≤ n →
    k ≤ n →
    k + r = n + 1 →
    Module.finrank F C = n - r + 1 ∧
    (∀ v ∈ C, v ≠ 0 → r ≤ hammingWeight v) ∧
    (∃ v ∈ C, v ≠ 0 ∧ hammingWeight v = r) ∧
    (∀ a : ℕ, a < n → ((fun j : ℕ => (a * q ^ j) % n) '' Set.univ) = {a}) ∧
    euclideanDual C = rsCodeDim n (n - k) α ∧
    ((n < 2 * k) ↔ (r : ℚ) < ((n : ℚ) + 1) / 2) ∧
    ((n < 2 * k) → euclideanDual C ≤ C) ∧
    ((r : ℚ) < ((n : ℚ) + 1) / 2 → euclideanDual C ≤ C) ∧
    definingSet C α = Set.Icc 1 r ∧
    definingSet (euclideanDual C) α = Set.Icc 1 (r - ell) ∧
    ((n < 2 * k) →
      ∀ c : ℕ, c ≤ ell →
        ∃ d' : ℕ, n - k + 1 ≤ d' ∧ EAQECC F (q + c - 1) (2 * k + 1 - q) d' c)

end Audit.A2889s9
