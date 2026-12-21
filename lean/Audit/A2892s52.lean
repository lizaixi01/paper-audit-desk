import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s52

def IsCharacter (G : Type*) [Group G] (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
    ∀ g : G, χ g = LinearMap.trace ℂ (Fin n → ℂ) (ρ g)

def IsIntegerValued (G : Type*) [Group G] (χ : G → ℂ) : Prop :=
  ∀ g : G, ∃ z : ℤ, χ g = (z : ℂ)

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Fintype G] (χ : G → ℂ),
    IsCharacter G χ →
    IsIntegerValued G χ →
    ∀ (g : G) (p π : ℕ),
      Nat.Prime p →
      orderOf g = p ^ π →
      ∃ a b : ℤ,
        χ g = (a : ℂ) ∧
        χ (1 : G) = (b : ℂ) ∧
        (p : ℤ) ∣ (a - b)

end Audit.A2892s52
