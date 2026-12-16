import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3070s5

def hkSub {G : Type} [CommGroup G] (H K : Subgroup G) : Subgroup G := H ⊔ K

def deltaSet {G : Type} [CommGroup G] (H K : Subgroup G) : Set (↥H × ↥K) :=
  {p | ((p.1 : G)) = ((p.2 : G))⁻¹}

def deltaSub {G : Type} [CommGroup G] (H K : Subgroup G) : Subgroup (↥H × ↥K) :=
  Subgroup.closure (deltaSet H K)

def cosetK {G : Type} [CommGroup G] (K : Subgroup G) (h : G) : Set G :=
  {h * k | k : ↥K}

def cosetHK {G : Type} [CommGroup G] (H K : Subgroup G) (h : G) : Set G :=
  {h * k | k : ↥(H ⊓ K)}

def claim_1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (H K : Subgroup G),
    (∀ h₁ h₂ : ↥H,
      (cosetK K (h₁ : G) = cosetK K (h₂ : G))
        ↔ (cosetHK H K (h₁ : G) = cosetHK H K (h₂ : G)))
    ∧ Nonempty ((↥(hkSub H K)) ⧸ (K.subgroupOf (hkSub H K))
          ≃* (↥H) ⧸ ((H ⊓ K).subgroupOf H))
    ∧ (K.subgroupOf (hkSub H K)).index = ((H ⊓ K).subgroupOf H).index
    ∧ Nonempty (((↥H × ↥K) ⧸ (deltaSub H K)) ≃* ↥(hkSub H K))
    ∧ Nat.card ↥H * Nat.card ↥K
        = Nat.card ↥(hkSub H K) * Nat.card ↥(H ⊓ K)

end Audit.A3070s5
