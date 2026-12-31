import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s4

abbrev ambientVectorSpace (q n : ℕ) := Fin n → ZMod q

abbrev generalLinearGroup (q n : ℕ) :=
  (ambientVectorSpace q n) ≃ₗ[ZMod q] (ambientVectorSpace q n)

def leftCosetSet {G : Type} [Group G] (g : G) (H : Set G) : Set G :=
  {x : G | ∃ h : G, h ∈ H ∧ x = g * h}

def rightCosetSet {G : Type} [Group G] (g : G) (H : Set G) : Set G :=
  {x : G | ∃ h : G, h ∈ H ∧ x = h * g}

def paperNormalizerSet {G : Type} [Group G] (H : Set G) : Set G :=
  {g : G | leftCosetSet g H = rightCosetSet g H}

def singerSubgroupSet {G : Type} [Group G] (x : G) : Set G :=
  {g : G | ∃ i : ℤ, g = x ^ i}

def IsSingerSubgroup {G : Type} [Group G] (m : ℕ) (H : Set G) : Prop :=
  ∃ x : G, orderOf x = m ∧ H = singerSubgroupSet x

def claim_1 : Prop :=
  ∀ (q n : ℕ), Nat.Prime q → 0 < n →
    ∀ H : Set (generalLinearGroup q n),
      IsSingerSubgroup (q ^ n - 1) H →
        paperNormalizerSet H = paperNormalizerSet (paperNormalizerSet H)

end Audit.A2706s4
