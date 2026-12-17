import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s1

abbrev Q1Bits (n : ℕ) := Fin n → ZMod 2
abbrev Q1Error (n : ℕ) := Q1Bits n × Q1Bits n

def q1Dot {n : ℕ} (a b : Q1Bits n) : ZMod 2 :=
  ∑ i, a i * b i

def q1Dual {n : ℕ} (S : Submodule (ZMod 2) (Q1Error n)) (e : Q1Error n) : Prop :=
  ∀ s ∈ S, q1Dot e.1 s.2 + q1Dot s.1 e.2 = 0

def q1Weight {n : ℕ} (e : Q1Error n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => e.1 i ≠ 0 ∨ e.2 i ≠ 0).card

-- The amplitude at x after X(a)Z(b) comes from the input at x+a.
-- A global phase is absorbed in the scalar in the Knill-Laflamme condition.
noncomputable def q1Amplitude {n k : ℕ}
    (V : Matrix (Q1Bits n) (Fin (2 ^ k)) ℂ) (e : Q1Error n)
    (x : Q1Bits n) (j : Fin (2 ^ k)) : ℂ :=
  let y := x + e.1
  if q1Dot e.2 y = 0 then V y j else -(V y j)

def q1Corrects (n k t : ℕ) : Prop :=
  ∃ V : Matrix (Q1Bits n) (Fin (2 ^ k)) ℂ,
    (∀ i j, (∑ x, star (V x i) * V x j) = if i = j then 1 else 0) ∧
    (∀ e f : Q1Error n, q1Weight e ≤ t → q1Weight f ≤ t →
      ∃ c : ℂ, ∀ i j,
        (∑ x, star (q1Amplitude V e x i) * q1Amplitude V f x j) =
          if i = j then c else 0)

-- Section 2, Theorem 1. The dimension equation also enforces k ≤ n.
def claim_1 : Prop :=
  ∀ (n k d : ℕ) (S : Submodule (ZMod 2) (Q1Error n)),
    0 < d →
    Module.finrank (ZMod 2) S + k = n →
    (∀ s ∈ S, q1Dual S s) →
    (∀ e : Q1Error n, q1Dual S e → e ∉ S → d ≤ q1Weight e) →
    q1Corrects n k ((d - 1) / 2)

end Audit.A4037s1
