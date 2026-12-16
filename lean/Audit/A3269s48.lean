import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s48

noncomputable def paperR1 (p q k : ℕ) : ℝ :=
  -((-1 : ℝ) ^ (k / p)) * (Nat.choose (q / p - 1) (k / p) : ℝ)

noncomputable def paperR2 (p q k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), paperR1 p q i

noncomputable def paperS {F : Type*} [Field F] [Fintype F]
    (p q k : ℕ) (b : F) : ℝ := by
  classical
  exact if h : ∃ c : ZMod p, (c.val : F) = b then
    let c := Classical.choose h
    ∑ i ∈ Finset.range (k + 1),
      if i % p = c.val % p then paperR1 p q i else 0
  else 0

def claim_1 : Prop :=
  ∃ (F : Type*) (_ : Field F) (_ : Fintype F)
    (p : ℕ) (_ : Fact p.Prime) (_ : ringChar F = p)
    (k : ℕ) (b : F),
    let q := Fintype.card F
    p < q →
      paperR2 p q k - (q : ℝ) * paperS p q k b ≤
        ((q : ℝ) - (p : ℝ)) * (Nat.choose (q / p - 1) (k / p) : ℝ)

end Audit.A3269s48
