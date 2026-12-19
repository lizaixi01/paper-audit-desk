import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8426

/-- Normalized character-sum factor from the proof of Theorem 1.5.

For a primitive character of conductor p to the l, the sum over a mod p to the l
of chi(a) times conj(chi(a + b)) is 0 when the p-adic valuation i of b is at most
l - 2, is -p to the l - 1 when i equals l - 1, and is phi(p to the l) when
i is at least l. Dividing by p to the l gives the values below. -/
noncomputable def charSumFactor (p l i : ℕ) : ℂ :=
  if i + 1 < l then 0 else if i + 1 = l then -(1 / (p : ℂ)) else 1 - 1 / (p : ℂ)

/-- The local factor M_{p^l}(f, conj f, d) of Theorem 1.5, as computed in its
proof: the sum over j of the weight |f(p^j)|^2 / p^j times the normalized
character sum above, where j runs over the p-adic divisors of d. -/
noncomputable def localFactor (f : ℕ → ℂ) (p l : ℕ) (d : ℤ) : ℂ :=
  ∑ j ∈ Finset.range (padicValNat p d.natAbs + 1),
    (star (f (p ^ j)) * f (p ^ j) / (p : ℂ) ^ j) *
      charSumFactor p l (padicValNat p d.natAbs - j)

/-- Theorem 1.5, local factor formula: M_{p^l}(f, conj f, d) equals 0 if
p^{l-1} does not divide d, equals 1 - 1/p if p^{l-1} exactly divides d, and
equals (1 - 1/p) sum_{j=0}^k |f(p^j)|^2 / p^j - |f(p^k)|^2 / p^k if
p^{l+k} exactly divides d, for any k >= 0. -/
def claim_1 : Prop :=
  ∀ (f : ℕ → ℂ) (p l : ℕ) (d : ℤ),
    (∀ n, ‖f n‖ ≤ 1) →
    (f 1 = 1 ∧ ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n) →
    Nat.Prime p → 1 ≤ l → d ≠ 0 →
    localFactor f p l d =
      if padicValNat p d.natAbs + 1 < l then 0
      else if padicValNat p d.natAbs + 1 = l then 1 - 1 / (p : ℂ)
      else (1 - 1 / (p : ℂ)) *
          ∑ j ∈ Finset.range (padicValNat p d.natAbs - l + 1),
            (star (f (p ^ j)) * f (p ^ j) / (p : ℂ) ^ j)
        - star (f (p ^ (padicValNat p d.natAbs - l))) *
            f (p ^ (padicValNat p d.natAbs - l)) /
            (p : ℂ) ^ (padicValNat p d.natAbs - l)

end Audit.A8426
