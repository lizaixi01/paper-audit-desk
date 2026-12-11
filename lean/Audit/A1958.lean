import Mathlib

set_option autoImplicit false

namespace Audit.A1958

/-- Lemma 2.5(a): the order of q modulo 2^k for an odd prime power q. -/
def claim_1 : Prop :=
  ∀ (q p k : ℕ),
    (hqpow : ∃ (r e : ℕ), r.Prime ∧ Odd r ∧ 0 < e ∧ q = r ^ e) →
    p.Prime → Odd p → p ∣ (q ^ 2 - 1) →
    let k₀ := padicValNat 2 (q - 1)
    (hk : 0 < k) →
      let hq : Odd q := by
        rcases hqpow with ⟨r, e, hr, hod, he, rfl⟩
        exact hod.pow
      let hu : IsUnit (q : ZMod (2 ^ k)) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < k)]
        exact Nat.coprime_two_right.mpr hq
      orderOf hu.unit =
        if 1 ≤ k ∧ k ≤ k₀ then 1 else 2 ^ (k - k₀)

end Audit.A1958
