import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s12

noncomputable def paperFalling (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => paperFalling x k * (x - (k : ℝ))

noncomputable def paperChoose (x : ℝ) (k : ℕ) : ℝ :=
  paperFalling x k / (Nat.factorial k : ℝ)

noncomputable def subsetSumCount (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  ((D.powersetCard k).filter (fun s => ∑ x ∈ s, x = b)).card

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    let q := Fintype.card F
    let p := ringChar F
    p < q →
    ∀ (D : Finset F) (n k : ℕ) (b : F),
      D.card = n → 1 ≤ k → k ≤ n → n ≤ q - 2 →
      |(subsetSumCount F k b D : ℝ) - (1 / (q : ℝ)) * paperChoose (n : ℝ) k| ≤
        ((q : ℝ) - (p : ℝ)) / (q : ℝ) *
          paperChoose ((k + q - n - 2 : ℕ) : ℝ) (q - n - 2) *
          paperChoose ((q / p - 1 : ℕ) : ℝ) (k / p)

end Audit.A3922s12
