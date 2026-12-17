import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s51

def N {p : ℕ} [Fact p.Prime] (k : ℕ) (b : ZMod p) (D : Finset (ZMod p)) : ℕ :=
  ((D.powersetCard k).filter fun s => (∑ a ∈ s, a) = b).card

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : Finset (ZMod p)) (k : ℕ) (b : ZMod p),
    1 ≤ k → k ≤ D.card → D.card ≤ p - 2 →
    let c := p - D.card
    ∃ M : ℕ, 0 ≤ M ∧ M ≤ Nat.choose (k + c - 2) k ∧
      (N k b D : ℚ) =
        ((Nat.choose (p - c) k : ℚ) - (-1 : ℚ) ^ k * Nat.choose (k + c - 1) k) /
          (p : ℚ) + (-1 : ℚ) ^ k * M

end Audit.A4030s51
