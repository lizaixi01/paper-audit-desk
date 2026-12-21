import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s3

def claim_1 : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ q : ℕ, 1 ≤ q → 0 ≤ ψ q ∧ ψ q ≤ (1 : ℝ) / 2) →
    let A : Set ℝ :=
      { α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
        Set.Infinite { p : ℤ × ℕ | 1 ≤ p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧
          |α - (p.1 : ℝ) / (p.2 : ℝ)| ≤ ψ p.2 / (p.2 : ℝ) } }
    let S : Set ℝ :=
      { β : ℝ | 0 ≤ β ∧
        Summable (fun q : ℕ => if q = 0 then 0 else (Nat.totient q : ℝ) * (ψ q / (q : ℝ)) ^ β) }
    let s : ENNReal := sInf (Set.image ENNReal.ofReal S)
    dimH A = min s 1

end Audit.A2687s3
