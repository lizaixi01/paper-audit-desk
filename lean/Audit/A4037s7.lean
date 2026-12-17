import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s7

-- The pair (a,b) represents ωa + ω²b over GF(2), with ω² = ω + 1.
abbrev Q7Symbol := Bool × Bool
abbrev Q7Word (n : ℕ) := Fin n → Q7Symbol

def q7Add (x y : Q7Symbol) : Q7Symbol :=
  (Bool.xor x.1 y.1, Bool.xor x.2 y.2)

-- Multiplication by ω sends ωa + ω²b to ωb + ω²(a+b).
def q7Omega (x : Q7Symbol) : Q7Symbol :=
  (x.2, Bool.xor x.1 x.2)

def q7Support {n : ℕ} (u : Q7Word n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => u i ≠ (false, false))

-- Tr(x conjugate(y)) in this basis is a b' + b a' in GF(2).
def q7TraceTerm (x y : Q7Symbol) : Bool :=
  Bool.xor (x.1 && y.2) (x.2 && y.1)

def q7InDual {n : ℕ} (C : Finset (Q7Word n)) (u : Q7Word n) : Prop :=
  ∀ v ∈ C, (Finset.univ.filter (fun i => q7TraceTerm (u i) (v i) = true)).card % 2 = 0

-- For k = 0 the paper takes the minimum over nonzero words of C itself.
def q7DistanceWord {n : ℕ} (C : Finset (Q7Word n)) (k : ℕ) (u : Q7Word n) : Prop :=
  if k = 0 then u ∈ C ∧ u ≠ (fun _ => (false, false))
  else q7InDual C u ∧ u ∉ C

def q7LinearCode {n : ℕ} (C : Finset (Q7Word n)) (k d : ℕ) : Prop :=
  k ≤ n ∧ C.card = 2 ^ (n - k) ∧
  (fun _ => (false, false)) ∈ C ∧
  (∀ u ∈ C, ∀ v ∈ C, (fun i => q7Add (u i) (v i)) ∈ C) ∧
  (∀ u ∈ C, (fun i => q7Omega (u i)) ∈ C) ∧
  (∀ u ∈ C, q7InDual C u) ∧
  (k = 0 → ∀ u, q7InDual C u → u ∈ C) ∧
  (∀ u, q7DistanceWord C k u → d ≤ (q7Support u).card) ∧
  (∃ u, q7DistanceWord C k u ∧ (q7Support u).card = d)

-- S encodes a binary word. Orthogonality to the span is equivalent to
-- even intersection with each generating support.
def q7BinaryDualWeight {n : ℕ} (C : Finset (Q7Word n)) (m : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = m ∧ ∀ u ∈ C, (S ∩ q7Support u).card % 2 = 0

def claim_1 : Prop :=
  ∀ (n k d : ℕ) (C : Finset (Q7Word n)), q7LinearCode C k d →
    ∀ m : ℕ, q7BinaryDualWeight C m →
      ∃ (k' d' : ℕ) (C' : Finset (Q7Word (n - m))),
        q7LinearCode C' k' d' ∧ k - m ≤ k' ∧ d ≤ d'

end Audit.A4037s7
