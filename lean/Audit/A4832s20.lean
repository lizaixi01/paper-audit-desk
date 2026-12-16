import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s20

-- Blind second formalisation of 2404.07500v3:
-- Prime-square case in the proof of Theorem 1.4, p. 7:
-- For n = p^2 with prime p >= 3,
-- (1 / (p - 1)) * m(Z_p x Z_p) = 1 / (p - 1) + (p + 1) / p <= m(Z_{p^2}).
noncomputable def invOrderSum (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ a : G, (1 : ℝ) / (orderOf a : ℝ)

def claim_1 : Prop :=
  ∀ (p : ℕ) (_hp : Nat.Prime p) (hp3 : 3 ≤ p),
    haveI : NeZero p := ⟨by omega⟩
    haveI : NeZero (p ^ 2) := ⟨by
      have hp0 : 0 < p := by omega
      positivity⟩
    (1 : ℝ) / ((p : ℝ) - 1) *
        invOrderSum (Multiplicative (ZMod p) × Multiplicative (ZMod p)) =
      (1 : ℝ) / ((p : ℝ) - 1) + ((p : ℝ) + 1) / (p : ℝ) ∧
    (1 : ℝ) / ((p : ℝ) - 1) + ((p : ℝ) + 1) / (p : ℝ) ≤
      invOrderSum (Multiplicative (ZMod (p ^ 2)))

end Audit.A4832s20
