import Mathlib

set_option autoImplicit false

namespace Audit.A1747s3

def f1 (n : ℕ) : ℚ := 9 * (1 + n + 13 * n ^ 2)

def f2 (n : ℕ) : ℚ := 4 * (8 + 9 * n + 15 * n ^ 2 + 26 * n ^ 3)

def f3 (n : ℕ) : ℚ := 4 * (8 - 3 * n + 3 * n ^ 2 + 26 * n ^ 3)

def f4 (n : ℕ) : ℚ := 5 * (5 + 10 * n - 36 * n ^ 2 + 26 * n ^ 3)

def gutmanO (n : ℕ) : ℚ :=
  (4 * f1 n + 2 * f2 n + 2 * f3 n + 2 * f4 n) / 2

def claim_1 : Prop :=
  ∀ n : ℕ, gutmanO n = 107 + 92 * n + 126 * n ^ 2 + 338 * n ^ 3

end Audit.A1747s3
