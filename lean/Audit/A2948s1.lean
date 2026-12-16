import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s1

def mulSet {G : Type*} [Group G] (E F : Set G) : Set G :=
  {z | ∃ e ∈ E, ∃ f ∈ F, e * f = z}

def powSet {G : Type*} [Group G] (S : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => mulSet (powSet S n) S

def ballSet {G : Type*} [Group G] (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ n : ℕ, (n : ℝ) ≤ R ∧ g ∈ powSet S n}

def IsFGGroup {G : Type*} [Group G] (S : Set G) : Prop :=
  S.Finite ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
    ∀ g : G, ∃ n : ℕ, g ∈ powSet S n

def IsKRSubgroup {A B : Type*} [Group A] [Group B] (SA : Set A) (SB : Set B)
    (K R : ℝ) (ι : B →* A) : Prop :=
  0 < K ∧ 0 < R ∧ Function.Injective ι ∧ IsFGGroup SA ∧ IsFGGroup SB ∧
    (∀ s ∈ SB, ι s ∈ ballSet SA R) ∧
    ballSet SA (K + 1) ⊆ mulSet (ballSet SA K) (ι '' ballSet SB K)

def claim_1 : Prop :=
  ∀ (G G' G'' : Type*) [Group G] [Group G'] [Group G'']
    (S : Set G) (S' : Set G') (S'' : Set G'')
    (K R K' R' : ℝ) (ι' : G' →* G) (ι'' : G'' →* G'),
    IsKRSubgroup S S' K R ι' →
    IsKRSubgroup S' S'' K' R' ι'' →
    IsKRSubgroup S S'' (K * K' * (K + R * K' + 1)) (R * R') (ι'.comp ι'')

end Audit.A2948s1
