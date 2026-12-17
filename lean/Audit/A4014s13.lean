import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4014s13

set_option maxHeartbeats 100000 in
private def lehmerTable : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
    let prior := lehmerTable n
    prior ++ [-(∑ j ∈ Finset.range (n + 1),
      (Nat.choose (3 * (n + 1)) (3 * j) : ℤ) * (prior[j]?).getD 0)]

private def lehmerMultiple (n : ℕ) : ℤ :=
  ((lehmerTable n)[n]?).getD 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ,
    lehmerMultiple (3 * n) ≡ (-1 : ℤ) ^ n [ZMOD 27] ∧
    lehmerMultiple (3 * n + 1) = -((-1 : ℤ) ^ n) ∧
    lehmerMultiple (3 * n + 2) ≡ (-1 : ℤ) ^ n * (-8) [ZMOD 27]

end Audit.A4014s13
