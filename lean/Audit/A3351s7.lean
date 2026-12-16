import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s7

-- Global conventions of the paper (Specialty: the example fixes q = 5, m = 2).
-- Z_q = {0,1,...,q-1} as an additive group: here Z_5.
-- xi = exp(2*pi*i/q) is not needed for this result (it lists sequences over Z_q).

-- The extended Boolean function f : Z_5^2 -> Z_5 is evaluated at the
-- q-ary representation (x_1, x_2) of the integer i, i.e. x_k is the k-th
-- q-ary digit: x = x_1 + x_2 * q.

def digit1 (i : ℕ) : ZMod 5 := ((i % 5 : ℕ) : ZMod 5)

def digit2 (i : ℕ) : ZMod 5 := (((i / 5) % 5 : ℕ) : ZMod 5)

-- Parameters of the example: alpha = 1, c_0 = 0,
-- (c_{1,1}, c_{1,2}) = (1,3), (c_{2,1}, c_{2,2}) = (2,4),
-- (c_{3,1}, c_{3,2}) = (1,1), (c_{4,1}, c_{4,2}) = (0,3).

def alphaE : ZMod 5 := 1

def c0E : ZMod 5 := 0

def c11 : ZMod 5 := 1
def c12 : ZMod 5 := 3
def c21 : ZMod 5 := 2
def c22 : ZMod 5 := 4
def c31 : ZMod 5 := 1
def c32 : ZMod 5 := 1
def c41 : ZMod 5 := 0
def c42 : ZMod 5 := 3

-- f(x) = alpha * sum_{k=1}^{m-1} x_{pi(k)} x_{pi(k+1)}
--          + sum_{l=1}^{q-1} sum_{k=1}^{m} c_{l,k} x_k^l + c_0,
-- with pi(1) = 2, pi(2) = 1, so x_{pi(1)} x_{pi(2)} = x_2 x_1.

def fE (i : ℕ) : ZMod 5 :=
  alphaE * digit2 i * digit1 i
    + (c11 * digit1 i ^ 1 + c12 * digit2 i ^ 1)
    + (c21 * digit1 i ^ 2 + c22 * digit2 i ^ 2)
    + (c31 * digit1 i ^ 3 + c32 * digit2 i ^ 3)
    + (c41 * digit1 i ^ 4 + c42 * digit2 i ^ 4)
    + c0E

-- The associated sequence of length q^m = 25 of f_n(x) = f(x) + n x_{pi(1)}
-- = f(x) + n x_2, for n = 0, 1, ..., q-1 = 4.

def fnSeq (n : ℕ) : List (ZMod 5) :=
  (List.range 25).map (fun i => fE i + (n : ZMod 5) * digit2 i)

-- The five sequences as printed in the example (f_1, f_2, f_3, f_4, f_5).

def s1 : List (ZMod 5) :=
  [0,4,3,3,0,1,1,1,2,0,3,4,0,2,1,4,1,3,1,1,2,0,3,2,3]

def s2 : List (ZMod 5) :=
  [0,4,3,3,0,2,2,2,3,1,0,1,2,4,3,2,4,1,4,4,1,4,2,1,2]

def s3 : List (ZMod 5) :=
  [0,4,3,3,0,3,3,3,4,2,2,3,4,1,0,0,2,4,2,2,0,3,1,0,1]

def s4 : List (ZMod 5) :=
  [0,4,3,3,0,4,4,4,0,3,4,0,1,3,2,3,0,2,0,0,4,2,0,4,0]

def s5 : List (ZMod 5) :=
  [0,4,3,3,0,0,0,0,1,4,1,2,3,0,4,1,3,0,3,3,3,1,4,3,4]

-- The printed lists f_1, ..., f_5 are exactly the sequences
-- f_n for n = 0, 1, 2, 3, 4 (with q^m = 25 entries).

def claim_1 : Prop :=
  fnSeq 0 = s1 ∧ fnSeq 1 = s2 ∧ fnSeq 2 = s3 ∧ fnSeq 3 = s4 ∧ fnSeq 4 = s5

end Audit.A3351s7
