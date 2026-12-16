import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s17

noncomputable def y2 (n k : ℕ) (lam : ℂ) : ℂ :=
  (1 / (((2 * k).factorial : ℕ) : ℂ)) *
    ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℕ) : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1),
          ((j.choose l : ℕ) : ℂ) * (2 * (l : ℂ) - (j : ℂ)) ^ n *
            lam ^ (2 * (l : ℤ) - (j : ℤ))

noncomputable def lucasRootA : ℂ := (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)

noncomputable def lucasRootB : ℂ := (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)

noncomputable def lucasOrder (k n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    ((k.choose j : ℕ) : ℂ) *
      ((j : ℂ) * lucasRootA + ((k : ℂ) - (j : ℂ)) * lucasRootB) ^ n

def claim_1 : Prop :=
  ∀ (a b c : ℂ) (n k : ℕ),
    a + b = 1 → a * b = -1 → (a - b) / 2 = c → c = ((Real.sqrt 5 : ℝ) : ℂ) / 2 →
    lucasOrder k n =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℕ) : ℂ) * (((2 * j).factorial : ℕ) : ℂ) * (-2 : ℂ) ^ (k - j) *
          ∑ m ∈ Finset.range (n / 2 + 1),
            ((n.choose (2 * m) : ℕ) : ℂ) * c ^ (2 * m) * y2 m j 1 *
              ((k : ℂ) / 2) ^ (n - 2 * m)

end Audit.A3064s17
