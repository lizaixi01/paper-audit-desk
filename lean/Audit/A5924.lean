import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5924

def sparsePowers (b k n : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card ≤ k ∧ n = ∑ i ∈ s, b ^ i

def claim_1 : Prop :=
  ∀ x : ℕ, sparsePowers 2 22 (3 ^ x) ↔ x ≤ 25

def claim_2 : Prop :=
  (∀ x : ℕ, sparsePowers 3 25 (2 ^ x) ↔ x = 0 ∨ x = 2 ∨ x = 8) ∧
  (2 : ℕ)^0 = 3^0 ∧ (2 : ℕ)^2 = 3^0 + 3^1 ∧
  (2 : ℕ)^8 = 3^0 + 3^1 + 3^2 + 3^5

def indetPower (p i m : ℕ) : Prop :=
  ∃ b : ℕ, b ≠ i ∧ Nat.ModEq m (p ^ b) (p ^ i)

def claim_3 : Prop :=
  ∀ (M u v R : ℕ), 0 < M → M = 2^u * 3^v * R → Nat.Coprime R 6 →
  ∀ (x y : ℕ) (c : ℤ), 2 < x → 0 < y →
    Int.ModEq M (3^y) (c + 2^x) →
    ¬ 2^(x-1) ∣ orderOf (3 : ZMod R) →
    ¬ 3^y ∣ orderOf (2 : ZMod R) →
    ∃ x' y' : ℕ, Int.ModEq M (3^y') (c + 2^x') ∧
      indetPower 2 x' M ∧ indetPower 3 y' M

def expCong (b z m e : ℤ) : Prop :=
  Int.ModEq m (b ^ e.toNat) (z * b ^ (-e).toNat)

def claim_4 : Prop :=
  (∀ z : ℤ, Int.ModEq 8 z 1 → ∀ u : ℕ, 3 ≤ u →
    ∃ e₀ : ℤ, (∀ e : ℤ, expCong 3 z (2^u) e ↔ Int.ModEq (2^(u-2)) e e₀) ∧
      (∀ x : ℕ, x ≤ u → Int.ModEq (2^x) z 1 → (2 : ℤ)^x ∣ 4 * e₀)) ∧
  (∀ z : ℤ, Int.ModEq 3 z 1 → ∀ v : ℕ, 1 ≤ v →
    ∃ e₀ : ℤ, (∀ e : ℤ, expCong 2 z (3^v) e ↔ Int.ModEq (2*3^(v-1)) e e₀) ∧
      (∀ y : ℕ, y ≤ v → Int.ModEq (3^y) z 1 → (2 : ℤ)*3^y ∣ 3 * e₀))

end Audit.A5924
