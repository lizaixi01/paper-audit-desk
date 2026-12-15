import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3921s68

noncomputable def lehmerEulerW : ℕ → ℚ :=
  fun n => Nat.strongRecOn n fun n ih =>
    if n = 0 then 1
    else if 3 ∣ n then
      -∑ k ∈ (Finset.range (n / 3)).attach,
        (Nat.choose n (3 * k.val) : ℚ) *
          ih (3 * k.val) (by
            have hk : k.val < n / 3 := Finset.mem_range.mp k.property
            omega)
    else 0

def claim_1 : Prop :=
  ∀ ω : ℂ, ω = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 →
    ∀ (α n : ℕ), 0 < α →
      (lehmerEulerW n : ℂ) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 / 3 : ℂ) ^ k * (Nat.choose (α + n) (n - k) : ℂ) *
            (Nat.choose (α + k - 1) k : ℂ) *
              ∑ p ∈ Finset.range (k + 1),
                ∑ q ∈ Finset.range (k + 1 - p),
                  (Nat.factorial k : ℂ) /
                      ((Nat.factorial p : ℂ) * (Nat.factorial q : ℂ) *
                        (Nat.factorial (k - p - q) : ℂ)) *
                    ((p : ℂ) + (q : ℂ) * ω + ((k - p - q : ℕ) : ℂ) * ω ^ 2) ^ n

end Audit.A3921s68
