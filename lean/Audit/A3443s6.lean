import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s6

def claim_1 : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] [Field K]
    (p s m q r e₁ i : ℕ) (α : K),
    (p.Prime ∧ 0 < s ∧ 0 < m ∧ q = p ^ s ∧ r = q ^ m ∧
     Fintype.card K = r ∧ orderOf α = r - 1 ∧
     0 < e₁ ∧ e₁ ∣ r - 1 ∧ i < e₁) →
    let subUnits : Finset K :=
      Finset.image (fun k : ℕ => α ^ (k * ((r - 1) / (q - 1)))) (Finset.range (q - 1))
    let cLHS : Finset K :=
      Finset.image (fun k : ℕ => α ^ (i + e₁ * k)) (Finset.range ((r - 1) / e₁))
    let d := Nat.gcd ((r - 1) / (q - 1)) e₁
    let cRHS : Finset K :=
      Finset.image (fun k : ℕ => α ^ (i + d * k)) (Finset.range ((r - 1) / d))
    let mult : ℕ := (q - 1) * d / e₁
    ∀ a : K,
      (subUnits.product cLHS).sum
        (fun pair => if pair.1 * pair.2 = a then 1 else 0) =
      if a ∈ cRHS then mult else 0

end Audit.A3443s6
