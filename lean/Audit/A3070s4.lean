import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s4

def IsCanonicalAdditiveCharacter (F : Type*) [Fintype F] [Field F]
    (psi : F → ℂ) : Prop :=
  psi 0 = 1 ∧
  (∀ x y : F, psi (x + y) = psi x * psi y) ∧
  (∀ x : F, psi (-x) = star (psi x)) ∧
  ((∀ a : F, a = 0 → ∑ x : F, psi (a * x) = (Fintype.card F : ℂ)) ∧
   (∀ a : F, a ≠ 0 → ∑ x : F, psi (a * x) = 0))

def IsCanonicalTrace (Fq Fr : Type*) [Fintype Fq] [Field Fq]
    [Fintype Fr] [Field Fr] (tr : Fr → Fq) : Prop :=
  (∀ x y : Fr, tr (x + y) = tr x + tr y) ∧
  (∀ x : Fr, tr (-x) = -tr x) ∧
  Function.Surjective tr

def CyclotomicClass (Fr : Type*) [Field Fr]
    (alpha : Fr) (N i : ℕ) : Set Fr :=
  {x | ∃ k : ℕ, x = alpha ^ (i + N * k)}

def GaussPeriod (Fr : Type*) [Field Fr]
    (psi : Fr → ℂ) (alpha : Fr) (N n i : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, psi (alpha ^ (i + N * k))

def OverlineEta (Fr : Type*) [Field Fr]
    (psi : Fr → ℂ) (alpha : Fr) (N n : ℕ) (a : Fr) : ℂ :=
  ∑ k ∈ Finset.range n, psi (a * alpha ^ (N * k))

noncomputable def CodewordWeight (Fq Fr : Type*) [Fintype Fq] [Field Fq]
    [Fintype Fr] [Field Fr] (u n : ℕ) (tr : Fr → Fq)
    (g a : Fin u → Fr) : ℕ := by
  classical
  exact ((Finset.range n).filter
    (fun i => tr (∑ j : Fin u, a j * g j ^ i) ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p q r m s u n : ℕ) (Fq Fr : Type*)
    [Fintype Fq] [Field Fq] [Fintype Fr] [Field Fr] [Algebra Fq Fr]
    (tr : Fr → Fq) (psi : Fr → ℂ) (alpha : Fr)
    (n_i N_i : Fin u → ℕ) (g_i a_i : Fin u → Fr),
    Nat.Prime p → 0 < s → 0 < m → 0 < u →
    q = p ^ s → r = q ^ m →
    Fintype.card Fq = q → Fintype.card Fr = r →
    IsCanonicalTrace Fq Fr tr →
    IsCanonicalAdditiveCharacter Fr psi →
    (∀ i : Fin u, 0 < n_i i ∧ 0 < N_i i ∧
      r - 1 = n_i i * N_i i ∧
      orderOf (g_i i) = n_i i ∧
      g_i i = alpha ^ N_i i) →
    (∀ i j : Fin u, i ≠ j → Nat.gcd (n_i i) (n_i j) = 1) →
    alpha ≠ 0 → orderOf alpha = r - 1 →
    n = ∏ i : Fin u, n_i i →
    q = 2 →
    ((CodewordWeight Fq Fr u n tr g_i a_i : ℕ) : ℂ) =
      (n : ℂ) / 2 -
        (1 / 2) * ∏ i : Fin u, OverlineEta Fr psi alpha (N_i i) (n_i i) (a_i i)

end Audit.A3070s4
