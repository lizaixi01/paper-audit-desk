import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2948s1

structure FinitelyGeneratedGroup (G : Type*) [Group G] where
  generators : Set G
  finite_generators : Set.Finite generators
  nonempty_generators : generators.Nonempty
  symmetric_generators : ∀ s ∈ generators, s⁻¹ ∈ generators
  generates : Subgroup.closure generators = ⊤

def IsFinitelyGeneratedSubgroup {G : Type*} [Group G]
    (H : Subgroup G) (S : Set G) : Prop :=
  Set.Finite S ∧ S.Nonempty ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure S = H

def ball {G : Type*} [Group G] (fg : FinitelyGeneratedGroup G) (R : ℝ) : Set G :=
  {g | ∃ w : List G, (w.length : ℝ) ≤ R ∧ (∀ s ∈ w, s ∈ fg.generators) ∧ w.prod = g}

def subBall {G : Type*} [Group G] (H : Subgroup G) (S : Set G) (R : ℝ) : Set G :=
  {g | ∃ w : List G, (w.length : ℝ) ≤ R ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g}

def productSet {G : Type*} [Group G] (E F : Set G) : Set G :=
  Set.image2 (· * ·) E F

def IsQuantitativeSubgroup {G : Type*} [Group G]
    (fg : FinitelyGeneratedGroup G) (H : Subgroup G) (S' : Set G) (K R : ℝ) : Prop :=
  IsFinitelyGeneratedSubgroup H S' ∧
  S' ⊆ ball fg R ∧
  ball fg (K + 1) ⊆ productSet (ball fg K) (subBall H S' K)

def IsRelativeQuantitativeSubgroup {G : Type*} [Group G]
    (H : Subgroup G) (S' : Set G) (H' : Subgroup G) (S'' : Set G) (K' R' : ℝ) : Prop :=
  H' ≤ H ∧
  IsFinitelyGeneratedSubgroup H' S'' ∧
  S'' ⊆ subBall H S' R' ∧
  subBall H S' (K' + 1) ⊆ productSet (subBall H S' K') (subBall H' S'' K')

def claim_1 : Prop :=
  ∀ {G : Type*} [Group G]
    (fg : FinitelyGeneratedGroup G)
    (H : Subgroup G) (S' : Set G)
    (H' : Subgroup G) (S'' : Set G)
    (K R K' R' : ℝ),
    0 < K → 0 < R → 0 < K' → 0 < R' →
    IsQuantitativeSubgroup fg H S' K R →
    IsRelativeQuantitativeSubgroup H S' H' S'' K' R' →
    IsQuantitativeSubgroup fg H' S'' (K * K' * (K + R * K' + 1)) (R * R')

end Audit.A2948s1
