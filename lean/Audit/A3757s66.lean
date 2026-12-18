import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s66

abbrev DegreeLaw := {ρ : ℕ →₀ ℚ // ∀ d, 0 ≤ ρ d}

def minmax (ρ : ℕ →₀ ℚ) (a b : ℕ) : Prop :=
  a ∈ ρ.support.erase 0 ∧ b ∈ ρ.support.erase 0 ∧
  ∀ i ∈ ρ.support.erase 0, a ≤ i ∧ i ≤ b

def step (x y : DegreeLaw) : Prop :=
  ∃ a b : ℕ, minmax x.val a b ∧
    ((a : ℚ)*x.val a ≤ (b : ℚ)*x.val b ∧
      y.val = x.val - Finsupp.single a (x.val a) - Finsupp.single b ((a:ℚ)/b*x.val a) ∨
    (b : ℚ)*x.val b ≤ (a : ℚ)*x.val a ∧
      y.val = x.val - Finsupp.single a ((b:ℚ)/a*x.val b) - Finsupp.single b (x.val b))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ (x y : DegreeLaw), step x y → y.val.support ⊂ x.val.support) ∧
  (∀ x : DegreeLaw, ∃ y : DegreeLaw, y.val.support.erase 0 = ∅ ∧
    Relation.ReflTransGen step x y)

end Audit.A3757s66
