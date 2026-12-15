import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s12

def fall (x : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (x - (i : ℝ))
noncomputable def gchoose (x : ℝ) (k : ℕ) : ℝ :=
  fall x k / (Nat.factorial k : ℝ)
def Ncount {F : Type} [Field F] [DecidableEq F] [Fintype F] (D : Finset F) (k : ℕ) (b : F) : ℕ :=
  ((D.powersetCard k).filter (fun S => ∑ x ∈ S, x = b)).card
noncomputable def claim_1 : Prop :=
  ∀ (p q n k : ℕ) (F : Type) [Field F] [DecidableEq F] [Fintype F],
    Nat.Prime p → Fintype.card F = q → CharP F p → p < q →
    ∀ (D : Finset F), D.card = n → 1 ≤ k → k ≤ n → n ≤ q - 2 →
    ∀ b : F,
      |(Ncount D k b : ℝ) - (1 / (q : ℝ)) * (n.choose k : ℝ)| ≤
        ((q : ℝ) - (p : ℝ)) / (q : ℝ) * ((k + q - n - 2).choose (q - n - 2) : ℝ) *
          gchoose ((q : ℝ) / (p : ℝ) - 1) (k / p)

end Audit.A3269s12
