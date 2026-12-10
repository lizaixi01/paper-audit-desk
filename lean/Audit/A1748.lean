import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1748

def sumImage {p : Nat} (a b : Finset (ZMod p)) : Finset (ZMod p) :=
  (a ×ˢ b).image (fun pair => pair.1 + pair.2)

def productImage {p : Nat} (a b : Finset (ZMod p)) : Finset (ZMod p) :=
  (a ×ˢ b).image (fun pair => pair.1 * pair.2)

def claim_1 : Prop :=
  ∃ scale : ℝ, 0 < scale ∧ ∃ threshold : Nat, ∀ p : Nat, Nat.Prime p → 2 < p →
    threshold ≤ p → ∀ a b c : Finset (ZMod p),
      a.card ≤ b.card → a.card ≤ c.card → a.card^2 ≤ p →
        scale * (a.card : ℝ)^8 * (b.card : ℝ)^2 * (c.card : ℝ)^2 ≤
          (((sumImage a b).card : ℝ) * ((productImage a c).card : ℝ))^5

end Audit.A1748
