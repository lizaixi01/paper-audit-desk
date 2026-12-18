import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s3

def entryValue (a : Fin 3) : Int := (a.val : Int) - 1

def rowAlternates (n : Nat) (M : Fin n → Fin n → Fin 3) (i : Fin n) : Prop :=
  ∀ j1 j2 : Fin n, j1 < j2 →
    entryValue (M i j1) ≠ 0 →
    entryValue (M i j2) ≠ 0 →
    (∀ j : Fin n, j1 < j → j < j2 → entryValue (M i j) = 0) →
    entryValue (M i j1) * entryValue (M i j2) = -1

def columnAlternates (n : Nat) (M : Fin n → Fin n → Fin 3) (j : Fin n) : Prop :=
  ∀ i1 i2 : Fin n, i1 < i2 →
    entryValue (M i1 j) ≠ 0 →
    entryValue (M i2 j) ≠ 0 →
    (∀ i : Fin n, i1 < i → i < i2 → entryValue (M i j) = 0) →
    entryValue (M i1 j) * entryValue (M i2 j) = -1

def isASM (n : Nat) (M : Fin n → Fin n → Fin 3) : Prop :=
  (∀ i : Fin n, (∑ j : Fin n, entryValue (M i j)) = 1) ∧
  (∀ j : Fin n, (∑ i : Fin n, entryValue (M i j)) = 1) ∧
  (∀ i : Fin n, rowAlternates n M i) ∧
  (∀ j : Fin n, columnAlternates n M j)

noncomputable def asmCount (n : Nat) : Nat :=
  Nat.card { M : Fin n → Fin n → Fin 3 // isASM n M }

def asmNumerator (n : Nat) : ℚ :=
  Finset.prod (Finset.range n) (fun k => (Nat.factorial (3 * k + 1) : ℚ))

def asmDenominator (n : Nat) : ℚ :=
  Finset.prod (Finset.range n) (fun k => (Nat.factorial (n + k) : ℚ))

def factorialRatio (n : Nat) : ℚ :=
  asmNumerator n / asmDenominator n

def productFormula (n : Nat) : ℚ :=
  Finset.prod (Finset.range n)
    (fun k => (Nat.factorial (3 * k + 1) : ℚ) / (Nat.factorial (n + k) : ℚ))

def claim_1 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    (asmCount n : ℚ) = factorialRatio n ∧
    factorialRatio n = productFormula n

end Audit.A3004s3
