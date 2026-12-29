import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Finite.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10790s1

def eyeCover {L : Type} [PartialOrder L] (u v : L) : Prop :=
  u < v ∧ ¬ ∃ z : L, u < z ∧ z < v

def eyeOpenSegment (a b p : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    p.1 = (1 - t) * a.1 + t * b.1 ∧
    p.2 = (1 - t) * a.2 + t * b.2

def eyePlanar (L : Type) [PartialOrder L] : Prop :=
  ∃ p : L → ℝ × ℝ, Function.Injective p ∧
    (∀ a b : L, eyeCover a b → (p a).2 < (p b).2) ∧
    (∀ a b z : L, eyeCover a b → ¬ eyeOpenSegment (p a) (p b) (p z)) ∧
    (∀ a b c d : L, eyeCover a b → eyeCover c d →
      ∀ q : ℝ × ℝ, eyeOpenSegment (p a) (p b) q →
        eyeOpenSegment (p c) (p d) q → a = c ∧ b = d)

def eyeDistributiveBase {L : Type} [Lattice L] (S : Set L) : Prop :=
  (∃ a ∈ S, ∃ b ∈ S, a ≠ b) ∧
  (∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S ∧ a ⊔ b ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
  eyePlanar ↥S

def eyeInsertion {L : Type} [PartialOrder L] (S : Set L) (x : L) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
    (∀ z ∈ S, (u < z ∧ z < v) ↔ (z = a ∨ z = b)) ∧
    (∀ z : L, u < z → z < v → eyeCover u z ∧ eyeCover z v) ∧
    (∀ z : L, z < x ↔ z ≤ u) ∧
    (∀ z : L, x < z ↔ v ≤ z)

-- [REPAIR] The sentence at lines 641–643 leaves finiteness implicit.
-- Section 5 specifies finite planar modular lattices at line 623.
def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [Finite L] [Nontrivial L],
    eyePlanar L →
    (∀ a b c : L, b ≤ a → a ⊓ (b ⊔ c) = b ⊔ (a ⊓ c)) →
    ∃ S : Set L, eyeDistributiveBase S ∧ ∀ x : L, x ∉ S → eyeInsertion S x

end Audit.A10790s1
