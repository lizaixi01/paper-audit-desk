import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s10

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Trace from GF(27) to GF(3): Tr(x) = x + x^3 + x^9. -/
def trq (x : F) : F := x + x ^ 3 + x ^ 9

/-- The codeword c_(a,b) for p = 3, m = 3, k = 2, i.e. (p^k+1)/2 = 5. -/
def codeword (pi : F) (a b : F) : Fin 26 → F :=
  fun t => trq (a * (-pi) ^ (t : ℕ) + b * pi ^ (5 * (t : ℕ)))

/-- The code C of the paper, as a set of vectors of length 26 = q^s - 1. -/
def codeSet (pi : F) : Set (Fin 26 → F) :=
  {c | ∃ a b, c = codeword pi a b}

/-- Hamming weight of a vector. -/
def wtOf (c : Fin 26 → F) : ℕ := Fintype.card {t : Fin 26 // c t ≠ 0}

/-- Number of codewords of a given weight. -/
noncomputable def countAt (pi : F) (w : ℕ) : ℕ := (codeSet pi ∩ {c | wtOf c = w}).ncard

/-- Being a GF(3)-linear subset: contains 0, closed under addition and under
    scalar multiplication by elements of the prime field {x | x^3 = x}. -/
def isLin (D : Set (Fin 26 → F)) : Prop :=
  (0 ∈ D) ∧
  (∀ c ∈ D, ∀ d ∈ D, c + d ∈ D) ∧
  (∀ x : F, x ^ 3 = x → ∀ c ∈ D, (fun t => x * c t) ∈ D)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    ringChar F = 3 →
    Fintype.card F = 27 →
    ∀ pi : F, orderOf pi = 26 →
      isLin (codeSet pi) ∧
      (codeSet pi).ncard = 3 ^ 6 ∧
      (∀ c ∈ codeSet pi, c ≠ 0 → 15 ≤ wtOf c) ∧
      (∃ c ∈ codeSet pi, wtOf c = 15) ∧
      countAt pi 0 = 1 ∧
      countAt pi 15 = 312 ∧
      countAt pi 18 = 260 ∧
      countAt pi 21 = 156 ∧
      (∀ w, w ∉ ({0, 15, 18, 21} : Set ℕ) → countAt pi w = 0) ∧
      (∀ D : Set (Fin 26 → F), isLin D → D.ncard = 3 ^ 6 →
        ∃ c ∈ D, c ≠ 0 ∧ wtOf c ≤ 15)

end Audit.A3473s10
