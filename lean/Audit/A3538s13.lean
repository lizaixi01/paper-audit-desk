import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3538s13

noncomputable def ι (a : ℕ) : ℕ := if a = 1 then 0 else a

noncomputable def v (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, (p + ι (n.factorization p))

noncomputable def L (n : ℕ) : ℕ := (Nat.digits 10 n).length

noncomputable def r (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.foldl (fun acc d => acc * 10 + d) 0

def claim_1 : Prop :=
  ∀ (p m f q β ℓ : ℕ),
    p.Prime →
    4 ≤ m →
    L p = m + 1 →
    ¬ (10 ∣ p) →
    p ≠ r p →
    v p = v (r p) →
    p < r p →
    ¬ (r p).Prime →
    r p = f * q ^ β →
    q.Prime →
    (∀ s ∈ (r p).primeFactors, s ≤ q) →
    q ^ β ∣ r p →
    ¬ (q ^ (β + 1) ∣ r p) →
    ℓ = L q →
    ℓ ≤ m - 1 →
    m ≤ L ((p : ℤ) - (q : ℤ) - (β : ℤ)).toNat ∧
    m ≤ L ((p : ℤ) - (q : ℤ) - (ι β : ℤ)).toNat ∧
    m ≤ L (v f)

end Audit.A3538s13
