import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s12

def p_ex3 : ℕ := 3
def m_ex3 : ℕ := 4
def eps_ex3 : ℤ := -1

def length_ex3 : ℕ := p_ex3^(m_ex3 - 1) + (eps_ex3 * (p_ex3 - 1) * p_ex3^((m_ex3 - 2) / 2)).toNat - 1
def wt1_ex3 : ℕ := (p_ex3 - 1) * (p_ex3^(m_ex3 - 2) + eps_ex3.toNat * p_ex3^((m_ex3 - 2) / 2))
def wt2_ex3 : ℕ := (p_ex3 - 1) * p_ex3^(m_ex3 - 2)
def count1_ex3 : ℕ := (p_ex3 - 1) * (p_ex3^(m_ex3 - 1) - eps_ex3.toNat * p_ex3^((m_ex3 - 2) / 2))
def count2_ex3 : ℕ := p_ex3^(m_ex3 - 1) + (eps_ex3 * (p_ex3 - 1) * p_ex3^((m_ex3 - 2) / 2)).toNat - 1
def dim_ex3 : ℕ := m_ex3
def mindist_ex3 : ℕ := wt1_ex3

def claim_1 : Prop :=
  length_ex3 = 20 ∧
  dim_ex3 = 4 ∧
  mindist_ex3 = 12 ∧
  count1_ex3 = 60 ∧
  count2_ex3 = 20 ∧
  wt1_ex3 = 12 ∧
  wt2_ex3 = 18 ∧
  (1 : Polynomial ℚ) + (count1_ex3 : Polynomial ℚ) • (Polynomial.X : Polynomial ℚ)^wt1_ex3 + (count2_ex3 : Polynomial ℚ) • (Polynomial.X : Polynomial ℚ)^wt2_ex3 =
    (1 : Polynomial ℚ) + 60 • (Polynomial.X : Polynomial ℚ)^12 + 20 • (Polynomial.X : Polynomial ℚ)^18

end Audit.A3140s12
