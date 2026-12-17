import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s45

open scoped BigOperators

abbrev Q45V (n : ℕ) := Fin n → ZMod 2
abbrev Q45U (n : ℕ) := Matrix (Q45V n) (Q45V n) ℂ

noncomputable def q45Eta : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

-- Since η⁴ = -1, these rational combinations give exactly ℚ[η].
def q45Coeff (z : ℂ) : Prop :=
  ∃ a b c d : ℚ, z = (a : ℂ) + (b : ℂ) * q45Eta +
    (c : ℂ) * q45Eta ^ 2 + (d : ℂ) * q45Eta ^ 3

def q45E (n : ℕ) : Set (Q45U n) :=
  {A | ∃ (k : Fin 4) (a b : Q45V n), ∀ u v : Q45V n,
    A u v = if u = v + a then
      Complex.I ^ k.val * (-1 : ℂ) ^ (∑ j : Fin n, b j * v j).val
    else 0}

noncomputable def q45Adj {n : ℕ} (A : Q45U n) : Q45U n :=
  Matrix.of fun u v => star (A v u)

def q45L (n : ℕ) : Set (Q45U n) :=
  {A | q45Adj A * A = 1 ∧ A * q45Adj A = 1 ∧
    (∀ u v, q45Coeff (A u v)) ∧
    (∀ B : Q45U n, B ∈ q45E n ↔ A * B * q45Adj A ∈ q45E n)}

def q45Real {n : ℕ} (S : Set (Q45U n)) : Set (Q45U n) :=
  {A | A ∈ S ∧ ∀ u v, (A u v).im = 0}

-- The identity tensor factors enforce equality on all bits except j.
def q45Hadamards (n : ℕ) : Set (Q45U n) :=
  {A | ∃ j : Fin n, ∀ u v : Q45V n,
    A u v = if (∀ k : Fin n, k ≠ j → u k = v k) then
      (-1 : ℂ) ^ (u j * v j).val / (Real.sqrt 2 : ℂ)
    else 0}

-- A quadratic form vanishes at zero and has biadditive polarization.
-- For m = 4 the polarization automatically takes values in {0, 2}.
def q45Quadratic {n m : ℕ} (φ : Q45V n → ZMod m) : Prop :=
  φ 0 = 0 ∧ ∃ B : Q45V n → Q45V n → ZMod m,
    (∀ x y, φ (x + y) = φ x + φ y + B x y) ∧
    (∀ x y z, B (x + y) z = B x z + B y z) ∧
    (∀ x y z, B x (y + z) = B x y + B x z)

def q45Diagonals (n m : ℕ) (ζ : ℂ) : Set (Q45U n) :=
  {A | ∃ φ : Q45V n → ZMod m, q45Quadratic φ ∧
    ∀ u v : Q45V n, A u v = if u = v then ζ ^ (φ v).val else 0}

-- All generators are unitary, so the adjoint implements group inversion.
def q45Generated {n : ℕ} (G : Set (Q45U n)) : Set (Q45U n) :=
  {A | ∀ S : Set (Q45U n), G ⊆ S → 1 ∈ S →
    (∀ B ∈ S, ∀ C ∈ S, B * C ∈ S) →
    (∀ B ∈ S, q45Adj B ∈ S) → A ∈ S}

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    q45L n = q45Generated (q45E n ∪ q45Hadamards n ∪ q45Diagonals n 4 Complex.I) ∧
    q45Real (q45L n) = q45Generated
      (q45Real (q45E n) ∪ q45Hadamards n ∪ q45Diagonals n 2 (-1))

end Audit.A4037s45
