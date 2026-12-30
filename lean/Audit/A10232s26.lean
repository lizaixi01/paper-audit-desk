import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s26

open Classical

def obeys_decay (p : ℕ) (R s : ℝ) (β : Fin p → ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin p),
    (∀ i j : Fin p, i ≤ j → |β (π j)| ≤ |β (π i)|) ∧
    (∀ k : Fin p, |β (π k)| ≤ R * ((k.val + 1 : ℕ) : ℝ) ^ ((-1 : ℝ) / s))

def claim_1 : Prop :=
  ∀ (p : ℕ) (R s σ : ℝ) (β : Fin p → ℝ),
    0 < p → 0 < R → 0 < s → s ≤ 1 → 0 < σ →
      obeys_decay p R s β →
      (((Finset.univ : Finset (Fin p)).filter (fun i => |β i| > σ)).card : ℝ) ≤
        (R / σ) ^ ((1 : ℝ) / s)

end Audit.A10232s26
