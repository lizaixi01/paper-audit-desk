import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s43

open scoped BigOperators

abbrev Q43V (n : ℕ) := Fin n → ZMod 2
abbrev Q43U (n : ℕ) := Matrix (Q43V n) (Q43V n) ℂ
abbrev Q43J (n : ℕ) := Fin n ⊕ Fin n
abbrev Q43M (n : ℕ) := Matrix (Q43J n) (Q43J n) (ZMod 2)

noncomputable def q43Eta : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

-- ℚ[η] consists of all rational polynomials in η reduced using η⁴ = -1.
def q43Coeff (z : ℂ) : Prop :=
  ∃ a b c d : ℚ, z = (a : ℂ) + (b : ℂ) * q43Eta +
    (c : ℂ) * q43Eta ^ 2 + (d : ℂ) * q43Eta ^ 3

-- Columns indexed by v represent i^k X(a) Z(b) applied to the basis ket v.
def q43E (n : ℕ) : Set (Q43U n) :=
  {A | ∃ (k : Fin 4) (a b : Q43V n), ∀ u v : Q43V n,
    A u v = if u = v + a then
      Complex.I ^ k.val * (-1 : ℂ) ^ (∑ j : Fin n, b j * v j).val
    else 0}

noncomputable def q43Adj {n : ℕ} (A : Q43U n) : Q43U n :=
  Matrix.of fun u v => star (A v u)

def q43L (n : ℕ) : Set (Q43U n) :=
  {A | q43Adj A * A = 1 ∧ A * q43Adj A = 1 ∧
    (∀ u v, q43Coeff (A u v)) ∧
    (∀ B : Q43U n, B ∈ q43E n ↔ A * B * q43Adj A ∈ q43E n)}

def q43Pair {n : ℕ} (x y : Q43J n → ZMod 2) : ZMod 2 :=
  ∑ j : Fin n, (x (.inl j) * y (.inr j) + y (.inl j) * x (.inr j))

def q43Sp (n : ℕ) : Set (Q43M n) :=
  {S | IsUnit S ∧ ∀ x y : Q43J n → ZMod 2,
    q43Pair (S.mulVec x) (S.mulVec y) = q43Pair x y}

-- A surjective homomorphism with kernel ⟨E, ηI⟩ presents the quotient.
-- The scalar ηI is central of order eight, so the kernel consists of η^k B.
def q43Quotient (n : ℕ) : Prop :=
  ∃ f : Q43U n → Q43M n,
    f '' (q43L n) = q43Sp n ∧
    (∀ A ∈ q43L n, ∀ B ∈ q43L n, f (A * B) = f A * f B) ∧
    (∀ A ∈ q43L n, f A = 1 ↔
      ∃ (k : Fin 8) (B : Q43U n), B ∈ q43E n ∧ A = (q43Eta ^ k.val) • B)

def q43Order (n : ℕ) : Prop :=
  Finite ↥(q43L n) ∧
  Nat.card ↥(q43L n) = 8 * Nat.card ↥(q43Sp n) * 2 ^ (2 * n) ∧
  Nat.card ↥(q43L n) = 2 ^ (n ^ 2 + 2 * n + 3) *
    ∏ j ∈ Finset.range n, (4 ^ (j + 1) - 1)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → q43Quotient n ∧ q43Order n

end Audit.A4037s43
