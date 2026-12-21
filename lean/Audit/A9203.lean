import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9203

def perfectCode {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ S : Set G, (1 : G) ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃! h : G, h ∈ H ∧ (g = h ∨ g * h⁻¹ ∈ S)

def invTransversal {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ T : Set G, (1 : G) ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧
    ∀ g : G, ∃! t : G, t ∈ T ∧ t * g⁻¹ ∈ H

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    perfectCode H ↔ invTransversal H

end Audit.A9203
