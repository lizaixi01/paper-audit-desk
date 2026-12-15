import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s2

-- Blind second-version statement of Theorem 4.1 (arXiv:2111.11901).
--
-- Paper data:
--   n = 2k, k >= 4, t >= 1, k - 1 + t <= n, 0 <= h < k, eta in F_q^*.
--   V_{k,t,h,eta} = { sum_{i=0}^{k-1} a_i x^i + eta a_h x^{k-1+t} }
--   C = C_{k,n}(alpha,v,t,h,eta) = { (v_i f(alpha_i))_i : f in V }.
--   u_i = prod_{j != i} (alpha_i - alpha_j)^{-1}
--   sigma_i = coeff of X^i in prod_j (X - alpha_j)
--           = (-1)^{n-i} * e_{n-i}(alpha).
--
-- Self-dual is w.r.t. the standard dot product sum_i x_i y_i.

/-- u_i = product over j != i of (alpha_i - alpha_j)^{-1}. -/
noncomputable def twU {F : Type*} [Field F] (n : ℕ) (α : Fin n → F) (i : Fin n) : F :=
  (Finset.univ.erase i).prod (fun j => (α i - α j)⁻¹)

/-- sigma_i: coefficient of X^i in prod_j (X - alpha_j). -/
noncomputable def twSigma {F : Type*} [Field F] (n : ℕ) (α : Fin n → F) (i : ℕ) : F :=
  (∏ j : Fin n, (Polynomial.X - Polynomial.C (α j)) : Polynomial F).coeff i

/-- A codeword: v_i * f(alpha_i), f in the twisted polynomial space. -/
noncomputable def twEval {F : Type*} [Field F] (n k t h : ℕ) (hh : h < k) (η : F)
    (α : Fin n → F) (v : Fin n → F) (a : Fin k → F) : Fin n → F :=
  fun i => v i * ((∑ j : Fin k, a j * (α i) ^ (j : ℕ)) +
                    η * a ⟨h, hh⟩ * (α i) ^ (k - 1 + t))

/-- The TGRS code C_{k,n}(alpha,v,t,h,eta) as a subspace of F^n. -/
noncomputable def twCode {F : Type*} [Field F] (n k t h : ℕ) (hh : h < k) (η : F)
    (α : Fin n → F) (v : Fin n → F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (twEval n k t h hh η α v))

/-- Dual code w.r.t. the Euclidean inner product sum_i x_i y_i. -/
noncomputable def twDual {F : Type*} [Field F] (n : ℕ)
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {y | ∀ x ∈ C, (∑ i : Fin n, x i * y i) = 0}
  zero_mem' := by
    intro x hx
    simp
  add_mem' := by
    intro a b ha hb x hx
    simp only [Pi.add_apply]
    have hlin : (∑ i : Fin n, x i * (a i + b i)) =
        (∑ i : Fin n, x i * a i) + (∑ i : Fin n, x i * b i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hlin, ha x hx, hb x hx, add_zero]
  smul_mem' := by
    intro c y hy x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    have hlin : (∑ i : Fin n, x i * (c * y i)) = c * (∑ i : Fin n, x i * y i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hlin, hy x hx, mul_zero]

/-- Self-duality of a code. -/
def twSelfDual {F : Type*} [Field F] (n : ℕ) (C : Submodule F (Fin n → F)) : Prop :=
  C = twDual n C

/-- Conditions (1)-(3) of Theorem 4.1. -/
def twConditions {F : Type*} [Field F] (n k t h : ℕ)
    (α : Fin n → F) (v : Fin n → F) (η : F) : Prop :=
  h + t = k ∧
  (∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, (v i) ^ 2 / twU n α i = lam) ∧
  ((∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → twSigma n α (n - m) = 0) ∧
    2 - η * twSigma n α (n - (2 * t - 1)) = 0)

/-- Theorem 4.1. Sufficient direction: conditions (1)-(3) imply self-dual.
    Converse direction: if h >= t and self-dual, then (1)-(3) hold. -/
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] (n k t h : ℕ) (hh : h < k)
      (α : Fin n → F) (v : Fin n → F) (η : F),
    (n = 2 * k ∧ 4 ≤ k ∧ 1 ≤ t ∧ k - 1 + t ≤ n ∧ η ≠ 0 ∧
      (∀ i : Fin n, v i ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → α i ≠ α j)) →
    (twConditions n k t h α v η →
        twSelfDual n (twCode n k t h hh η α v)) ∧
    (t ≤ h →
        twSelfDual n (twCode n k t h hh η α v) →
        twConditions n k t h α v η)

end Audit.A4065s2
