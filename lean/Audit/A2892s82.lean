import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s82

structure IntegralMatrix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def belongs (m : ℤ) (A : IntegralMatrix) : Prop :=
  A.a * A.d - A.b * A.c = 1 ∧ m ∣ A.c

def compose (A B : IntegralMatrix) : IntegralMatrix :=
  ⟨A.a*B.a + A.b*B.c, A.a*B.b + A.b*B.d,
   A.c*B.a + A.d*B.c, A.c*B.b + A.d*B.d⟩

def identity : IntegralMatrix := ⟨1,0,0,1⟩

def power (A : IntegralMatrix) : ℕ → IntegralMatrix
  | 0 => identity
  | k+1 => compose (power A k) A

def finiteOrder (A : IntegralMatrix) : Prop :=
  ∃ k : ℕ, 0 < k ∧ power A k = identity

def hasOrder (A : IntegralMatrix) (k : ℕ) : Prop :=
  0 < k ∧ power A k = identity ∧ ∀ j : ℕ, 0 < j → j < k → power A j ≠ identity

def rationalGroup (n h : ℤ) (M : ℚ × ℚ × ℚ × ℚ) : Prop :=
  ∃ a b c d : ℤ, a*d - b*(n/h)*c = 1 ∧
    M = ((a:ℚ),(b:ℚ)/h,(n:ℚ)*c,(d:ℚ))

def semicolonGroup (n h : ℤ) (M : ℚ × ℚ × ℚ × ℚ) : Prop :=
  ∃ a b c d : ℤ, a*d - b*(n/h)*c = 1 ∧
    M = ((a:ℚ),(b:ℚ)/h,(n:ℚ)*c,(d:ℚ)) ∧
    h ∣ a*c - b*d

def conjugate (h : ℤ) (A : IntegralMatrix) : ℚ × ℚ × ℚ × ℚ :=
  ((A.a:ℚ),(A.b:ℚ)/h,(h:ℚ)*A.c,(A.d:ℚ))

def fixes (A : IntegralMatrix) (p q r : ℤ) : Prop :=
  p*A.a^2+q*A.a*A.c+r*A.c^2 = p ∧
  2*p*A.a*A.b+q*(A.a*A.d+A.b*A.c)+2*r*A.c*A.d = q ∧
  p*A.b^2+q*A.b*A.d+r*A.d^2 = r

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n h : ℤ, 0 < n → 0 < h → h ∣ n → h ∣ (24 : ℤ) →
    IsCoprime (n/h - 1) h →
    (∀ M, semicolonGroup n h M → rationalGroup n h M) ∧
    (∀ M, rationalGroup n h M ↔ ∃ A, belongs (n/h) A ∧ M = conjugate h A) ∧
    ∀ A : IntegralMatrix, belongs (n/h) A →
      ((∀ p q r : ℤ, 0 < p → q^2 - 4*p*r < 0 → fixes A p q r → finiteOrder A) ∧
       (finiteOrder A → hasOrder A 2 ∨ hasOrder A 4 ∨ hasOrder A 6))

end Audit.A2892s82
