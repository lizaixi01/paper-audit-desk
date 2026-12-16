import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s6

def beta_sol_count {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (f : 𝔽 → 𝔽) (a b : 𝔽) : ℕ :=
  (Finset.univ.filter (fun xy : 𝔽 × 𝔽 =>
    (f xy.1 - f xy.2 = b) ∧ (f (xy.1 + a) - f (xy.2 + a) = b))).card

def bs_nu {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (f : 𝔽 → 𝔽) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : 𝔽 => b ≠ 0 ∧ beta_sol_count f 1 b = i)).card

def claim_1 : Prop :=
  ∀ (m k : ℕ) (hm : m > 0) (hk : k > 0) (𝔽 : Type*)
    [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽],
  let q := 2 ^ m
  Fintype.card 𝔽 = q ^ 2 →
  Nat.gcd k (q + 1) = 1 →
  let F_map : 𝔽 → 𝔽 := fun x => x ^ (k * (q - 1))
  (Even m →
    bs_nu F_map 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 2 ∧
    bs_nu F_map 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 1) ∧
  (Odd m →
    bs_nu F_map 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 3 ∧
    bs_nu F_map 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1 ∧
    bs_nu F_map 4 = 3)

end Audit.A3394s6
