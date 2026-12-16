import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s5

open scoped BigOperators

/-- The numbers $B(n,k)$ as defined in the paper: $B(n,k) = k!\, y_1(n,k;1)$
where $y_1(n,k;\lambda) = \frac{1}{k!}\sum_{j=0}^{k}\binom{k}{j} j^n \lambda^j$. -/
def Bnk (n k : ℕ) : ℚ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * (j : ℚ) ^ n

def claim_1 : Prop :=
  ∀ (d k : ℕ) (m : ℕ → ℚ),
    0 < d →
    (∀ i, i ≤ d → m i ∈ Set.univ) →
    m 0 ≠ 0 →
    ∑ v ∈ Finset.range d, m v * Bnk (d - v) k = (2 : ℚ) ^ ((k : ℤ) - (d : ℤ)) * (k.choose d : ℚ)

end Audit.A3064s5
