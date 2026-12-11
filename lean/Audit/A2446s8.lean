import Mathlib

set_option autoImplicit false

namespace Audit.A2446s8

noncomputable def ordB (a b : ℕ) : ℕ :=
  orderOf ((a : ZMod b))

noncomputable def claim_1 : Prop :=
  ∀ (q p k0 k1 k2 : ℕ),
    (∃ r e : ℕ, Nat.Prime r ∧ Odd r ∧ 0 < e ∧ q = r ^ e) →
    Nat.Prime p → Odd p → p ∣ q ^ 2 - 1 →
    k0 = padicValNat 2 (q - 1) →
    k1 = padicValNat p (q - 1) →
    k2 = padicValNat p (q + 1) →
    ∀ k : ℕ, 0 < k →
      ((1 ≤ k ∧ k ≤ k0) → ordB q (2 ^ k) = 1) ∧
      (k0 < k → ordB q (2 ^ k) = 2 ^ (k - k0))

end Audit.A2446s8
