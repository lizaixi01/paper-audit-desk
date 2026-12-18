import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7116

/-- The Jordan property with a prescribed bound. -/
def IsJordanGroupWith (G : Type) [Group G] (J : ℕ) : Prop :=
  0 < J ∧ ∀ K : Subgroup G, Finite K →
    ∃ A : Subgroup G, A ≤ K ∧ (A.subgroupOf K).Normal ∧
      (∀ a b : A, a * b = b * a) ∧ A.relIndex K ≤ J

/-- A group is Jordan if some positive bound witnesses the property above. -/
def IsJordanGroup (G : Type) [Group G] : Prop :=
  ∃ J : ℕ, IsJordanGroupWith G J

/-- A group is bounded if the orders of all its finite subgroups are uniformly bounded. -/
def IsBoundedGroup (G : Type) [Group G] : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ K : Subgroup G, Finite K → Nat.card K ≤ b

def claim_1 : Prop :=
  ∀ (n : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
    IsJordanGroup (Matrix.GeneralLinearGroup (Fin n) k)

def claim_2 : Prop :=
  ∀ (n : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)), IsJordanGroup G

def claim_3 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal],
    Finite H → IsJordanGroup G → IsJordanGroup (G ⧸ H)

def claim_4 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] [IsMulTorsionFree H],
    ∀ J : ℕ, IsJordanGroupWith (G ⧸ H) J → IsJordanGroupWith G J

def claim_5 : Prop :=
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂],
    IsJordanGroup G₁ → IsJordanGroup G₂ → IsJordanGroup (G₁ × G₂)

def claim_6 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal],
    IsBoundedGroup (G ⧸ H) → (IsJordanGroup G ↔ IsJordanGroup H)

def claim_7 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal],
    Finite H → Subgroup.center H = ⊥ → IsJordanGroup (G ⧸ H) → IsJordanGroup G

end Audit.A7116
