import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s9

def Polycyclic (G : Type*) [Group G] : Prop :=
  Group.FG G ∧ IsSolvable G

def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] (G' H : Subgroup G) (I J : ℕ),
    H ≤ G' →
    Nat.card (G ⧸ G') ≤ I →
    Nat.card (G' ⧸ H.comap G'.subtype) ≤ J →
    Polycyclic H →
    ∃ K : Subgroup G,
      K.Normal ∧ Polycyclic K ∧ Nat.card (G ⧸ K) ≤ Nat.factorial (I * J)

end Audit.A2948s9
