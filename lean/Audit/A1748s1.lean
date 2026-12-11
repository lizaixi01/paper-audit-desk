import Mathlib

set_option autoImplicit false

namespace Audit.A1748s1

def auxAdd {p : ℕ} (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.image (fun q : ZMod p × ZMod p => q.1 + q.2) (Finset.product A B)
def auxMul {p : ℕ} (A C : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.image (fun q : ZMod p × ZMod p => q.1 * q.2) (Finset.product A C)
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ), Nat.Prime p → Odd p → ∀ A B C : Finset (ZMod p), A.card ≤ B.card → A.card ≤ C.card → (A.card : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) → c * ((A.card : ℝ) ^ (8 / 5 : ℝ) * (B.card : ℝ) ^ (2 / 5 : ℝ) * (C.card : ℝ) ^ (2 / 5 : ℝ)) ≤ ((auxAdd A B).card : ℝ) * ((auxMul A C).card : ℝ)

end Audit.A1748s1
