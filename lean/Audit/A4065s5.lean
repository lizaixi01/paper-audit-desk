import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Image

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s5

/-- Standard Euclidean inner product on F^n. -/
def innerProd {F : Type*} [CommSemiring F] {n : ℕ} (a b : Fin n → F) : F :=
  ∑ i : Fin n, a i * b i

/-- Dual code C^⊥ of a code C ⊆ F^n. -/
def dualCode {F : Type*} [CommSemiring F] {n : ℕ} (C : Set (Fin n → F)) : Set (Fin n → F) :=
  { c' : Fin n → F | ∀ c ∈ C, innerProd c' c = 0 }

/-- A code C ⊆ F^n is self-dual if C = C^⊥. -/
def IsSelfDual {F : Type*} [CommSemiring F] {n : ℕ} (C : Set (Fin n → F)) : Prop :=
  C = dualCode C

/-- Evaluation of a (k, t, h, η)-twisted polynomial with coefficients a : Fin k → F at x. -/
def evalTwisted {F : Type*} [Field F] {k : ℕ} (t h : ℕ) (η : F) (a : Fin k → F) (x : F) : F :=
  (∑ i : Fin k, a i * x ^ (i : ℕ)) +
    if hh : h < k then η * a ⟨h, hh⟩ * x ^ (k - 1 + t) else 0

/-- Twisted generalized Reed-Solomon (TGRS) code C_{k, n}(α, v, t, h, η) over F. -/
def tgrsCode {F : Type*} [Field F] {k n : ℕ}
    (α v : Fin n → F) (t h : ℕ) (η : F) : Set (Fin n → F) :=
  { c : Fin n → F | ∃ a : Fin k → F, ∀ i : Fin n, c i = v i * evalTwisted t h η a (α i) }

/-- Theorem 4.6 of arXiv:2111.11901v2:
Let p be an odd prime, t, s, m positive integers with s | m/2, β ∈ F_{p^m}^* \ F_{p^s},
and η = -2 β^{-1}. Denote {α_1, ..., α_{p^s-1}} = {β + a | a ∈ F_{p^s}^*}. Then
C_{(p^s-1)/2, p^s-1}(α, v, 1, (p^s-1)/2 - 1, η) is self-dual, where v_i^2 = α_i^{-1}. -/
def claim_1 : Prop :=
  ∀ (p t s m : ℕ),
    Nat.Prime p →
    Odd p →
    0 < t →
    0 < s →
    0 < m →
    2 * s ∣ m →
    ∀ (F : Type) [Field F] [Fintype F],
      Fintype.card F = p ^ m →
      ∀ (β : F),
        β ≠ 0 →
        β ^ (p ^ s) ≠ β →
        ∀ (α : Fin (p ^ s - 1) → F),
          Function.Injective α →
          Set.range α = { x : F | ∃ a : F, a ≠ 0 ∧ a ^ (p ^ s) = a ∧ x = β + a } →
          ∀ (v : Fin (p ^ s - 1) → F),
            (∀ i : Fin (p ^ s - 1), (v i) ^ 2 = (α i)⁻¹) →
            IsSelfDual
              (tgrsCode (k := (p ^ s - 1) / 2) α v 1 ((p ^ s - 1) / 2 - 1) (-(2 : F) * β⁻¹))

end Audit.A4065s5
