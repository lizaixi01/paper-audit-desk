import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s48

def sim2_first_n : ℕ := 200
def sim2_first_p : ℕ := 1000
def sim2_first_s : ℕ := 5
def sim2_first_beta_l2 : ℚ := (3304 : ℚ) / 1000
def sim2_first_lasso_size : ℚ := 91
def sim2_first_lasso_error : ℚ := (1257 : ℚ) / 1000

def claim_1 : Prop :=
  sim2_first_n = 200 ∧
  sim2_first_p = 1000 ∧
  sim2_first_s = 5 ∧
  sim2_first_beta_l2 = (3304 : ℚ) / 1000 ∧
  sim2_first_lasso_size = 91 ∧
  sim2_first_lasso_error = (1257 : ℚ) / 1000 ∧
  (sim2_first_s : ℚ) < sim2_first_lasso_size ∧
  sim2_first_lasso_size < (sim2_first_n : ℚ) ∧
  (3304 : ℚ) / 3000 < sim2_first_lasso_error ∧
  sim2_first_lasso_error < sim2_first_beta_l2

end Audit.A10236s48
