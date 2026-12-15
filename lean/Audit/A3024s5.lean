import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s5

def HasMonochromaticTriple {V : Type*} (edge : V → V → Prop) (colour : V → Fin 4)
    (h : Finset V) : Prop :=
  ∃ a ∈ h, ∃ b ∈ h, ∃ c ∈ h,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    edge a b ∧ edge a c ∧ edge b c ∧
    colour a = colour b ∧ colour a = colour c

def MonochromaticDiagonal {V : Type*} (edge : V → V → Prop)
    (colour : V → Fin 4) (d : V × V) : Prop :=
  edge d.1 d.2 ∧ colour d.1 = colour d.2

def OptionC {V : Type*} (edge : V → V → Prop) (colour : V → Fin 4)
    (centre : V) (linking : Finset V) (opposite : V → V → Prop) : Prop :=
  ∃ x ∈ linking, ∃ y ∈ linking,
    opposite x y ∧ colour x = colour centre ∧ colour y = colour centre ∧
    ∀ z ∈ linking, z ≠ x → z ≠ y →
      ∃ w ∈ linking, w ≠ x → w ≠ y →
        colour z = colour w ∧ colour z ≠ colour centre

def claim_1 : Prop :=
  ∀ (V : Type*) (edge : V → V → Prop),
    (∀ x y, edge x y → edge y x) →
    ∀ (colour : V → Fin 4),
    ∀ (h : Fin 26 → Finset V),
    ∀ (j : Fin 2 → Finset V),
    ∀ (diagonal : Fin 6 → V × V),
    (∀ k, HasMonochromaticTriple edge colour (h k) → False) →
    (∀ (k : Fin 26), ∃ i : Fin 2, h k ⊆ j i) →
    ∀ d, MonochromaticDiagonal edge colour (diagonal d)

end Audit.A3024s5
