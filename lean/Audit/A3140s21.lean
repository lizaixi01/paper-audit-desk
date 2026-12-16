import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s21

-- Parameters from Example 9: p = 5, m = 4, Q(x) = Tr_1^4(x^{p^2+1})
-- epsilon = -1 (from Corollary 6, the Kasami Bent function)

def p : ℕ := 5
def m : ℕ := 4
def eps : ℤ := -1

-- |D_Q| = p^{m-1} + eps*(p-1)*p^{(m-2)/2} - 1 (from Lemma 3 / Table 2)
def cardDQ : ℕ := 5^3 + ((-1)*(5-1)*5^1).natAbs - 1
-- |D_Q| = 104

-- |overline{D_Q}| = (p^{m-1}-1)/(p-1) + eps * p^{(m-2)/2} (from Corollary 7 / Table 4)
-- = (125-1)/4 + (-1)*5 = 31 - 5 = 26
def cardDbar : ℤ := (5^3 - 1) / (5 - 1) + (-1) * 5^1

-- Weight enumerator coefficients for C_{\overline{D_Q}} (Table 4, p=5, m=4, eps=-1):
-- A_0 = 1
-- Weight p^{m-2} + eps*p^{(m-2)/2} = 25 - 5 = 20: A_{20} = (p-1)*(p^{m-1} - eps*p^{(m-2)/2}) = 4*(125+5) = 520
-- Weight p^{m-2} = 25: A_{25} = p^{m-1} + eps*(p-1)*p^{(m-2)/2} - 1 = 125 - 20 - 1 = 104
def A0 : ℕ := 1
def A20 : ℕ := (5-1) * (5^3 + (5-1) * 5^1)  -- 4*(125+20)=580... wait let me recompute
def A20_val : ℕ := 4 * 130  -- (p-1)*(p^{m-1} - eps*p^{(m-2)/2}) = 4*(125 - (-1)*5) = 4*130 = 520
def A25_val : ℕ := 5^3 - 4*5 - 1  -- p^{m-1} + eps*(p-1)*p^{(m-2)/2} - 1 = 125 + (-1)*4*5 - 1 = 104

-- Griesmer bound sum: sum_{i=0}^{k-1} ceil(d / p^i) for k=4, d=20, p=5
def griesmerSum : ℕ :=
  ⌈(20 : ℚ) / 5^0⌉₊ + ⌈(20 : ℚ) / 5^1⌉₊ + ⌈(20 : ℚ) / 5^2⌉₊ + ⌈(20 : ℚ) / 5^3⌉₊

def claim_1 : Prop :=
  cardDQ = 104 ∧
  cardDbar = 26 ∧
  A20_val = 520 ∧
  A25_val = 104 ∧
  griesmerSum = 26 ∧
  A0 + A20_val + A25_val = 5^4

end Audit.A3140s21
