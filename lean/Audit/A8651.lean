import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8651

-- Auxiliary definitions for arXiv:1701.04165, Some Bounds on Binary LCD Codes.
-- A binary code of length n is a subspace of (Fin n -> ZMod 2).
-- codeWeight is Hamming weight, codeDot is the standard dot product.
-- IsLCD C says C meets its dual trivially: a codeword orthogonal to every
-- codeword is zero. HasMinDist C d says d is the minimum weight of a nonzero
-- codeword. LCDval n k is the maximum d for which a binary [n,k,d] LCD code
-- exists, matching Definition 2.3 of the paper.

def codeWeight {α : Type} [Fintype α] (v : α -> ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def codeDot {α : Type} [Fintype α] (u v : α -> ZMod 2) : ZMod 2 :=
  ∑ i, u i * v i

def IsLCD {α : Type} [Fintype α] (C : Submodule (ZMod 2) (α -> ZMod 2)) : Prop :=
  ∀ v ∈ C, (∀ w ∈ C, codeDot v w = 0) -> v = 0

def HasMinDist {α : Type} [Fintype α] (C : Submodule (ZMod 2) (α -> ZMod 2)) (d : ℕ) : Prop :=
  (∃ v ∈ C, v ≠ 0 ∧ codeWeight v = d) ∧
    ∀ v ∈ C, v ≠ 0 -> d ≤ codeWeight v

noncomputable def LCDval (n k : ℕ) : ℕ :=
  sSup {d | ∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
    Module.finrank (ZMod 2) C = k ∧ IsLCD C ∧ HasMinDist C d}

-- Lemma 2.4: LCD[n,2] <= floor(2n/3) for n >= 2.
def claim_1 : Prop :=
  ∀ n : ℕ, 2 ≤ n -> LCDval n 2 ≤ 2 * n / 3

-- Proposition 2.5: LCD[n,2] = floor(2n/3) for n >= 2 with
-- n congruent to 1, 2, 3 or 4 modulo 6 (the paper writes 1, +-2, or 3).
def claim_2 : Prop :=
  ∀ n : ℕ, 2 ≤ n -> (n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4) ->
    LCDval n 2 = 2 * n / 3

-- Proposition 2.6: LCD[n,2] = floor(2n/3) - 1 for n >= 2 with
-- n congruent to 0 or -1 modulo 6.
def claim_3 : Prop :=
  ∀ n : ℕ, 2 ≤ n -> (n % 6 = 0 ∨ n % 6 = 5) ->
    LCDval n 2 = 2 * n / 3 - 1

-- Lemma 3.1: if n >= 8, any [n, n-3, d] binary code satisfies d <= 2.
def claim_4 : Prop :=
  ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n -> ZMod 2)) (d : ℕ),
    8 ≤ n -> Module.finrank (ZMod 2) C = n - 3 -> HasMinDist C d -> d ≤ 2

-- Proposition 3.2: LCD[n, n-i] = 2 for i >= 2 and n >= 2^i.
def claim_5 : Prop :=
  ∀ i n : ℕ, 2 ≤ i -> 2 ^ i ≤ n -> LCDval n (n - i) = 2

-- Proposition 3.6(i): if k >= 3 is odd, LCD[n,k] <= LCD[n,k-1] for n >= k.
def claim_6 : Prop :=
  ∀ n k : ℕ, 3 ≤ k -> Odd k -> k ≤ n -> LCDval n k ≤ LCDval n (k - 1)

-- Proposition 3.6(ii): if k >= 4 is even, LCD[n,k] <= LCD[n,k-2] for n >= k.
def claim_7 : Prop :=
  ∀ n k : ℕ, 4 ≤ k -> Even k -> k ≤ n -> LCDval n k ≤ LCDval n (k - 2)

-- Proposition 4.2(i): n even, k >= 1, n >= 6i implies there is no
-- [n, k, n-2i] LCD code, i.e. LCK[n, n-2i] = 0.
def claim_8 : Prop :=
  ∀ n k i : ℕ, Even n -> 1 ≤ k -> 6 * i ≤ n ->
    ¬ ∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
      Module.finrank (ZMod 2) C = k ∧ IsLCD C ∧ HasMinDist C (n - 2 * i)

-- Proposition 4.2(ii): n odd, k >= 1, n > 6i+3 implies there is no
-- [n, k, n-2i-1] LCD code, i.e. LCK[n, n-2i-1] = 0.
def claim_9 : Prop :=
  ∀ n k i : ℕ, Odd n -> 1 ≤ k -> 6 * i + 3 < n ->
    ¬ ∃ C : Submodule (ZMod 2) (Fin n -> ZMod 2),
      Module.finrank (ZMod 2) C = k ∧ IsLCD C ∧ HasMinDist C (n - 2 * i - 1)

end Audit.A8651
