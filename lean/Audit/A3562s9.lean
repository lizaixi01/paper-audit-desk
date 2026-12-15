import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s9

open scoped BigOperators

def IsFundamentalDomain {d : ℕ}
    (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet D ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ∃! γ : Γ, x - γ.1 ∈ D

noncomputable def LatticeCovolume {d : ℕ}
    (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {v : ℝ | ∃ D : Set (EuclideanSpace ℝ (Fin d)),
    IsFundamentalDomain Γ D ∧ v = (MeasureTheory.volume D).toReal}

def IsFullRank {d : ℕ} (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))) : Prop :=
  DiscreteTopology Γ ∧
    ∃ w : Fin d → Γ,
      LinearIndependent ℝ (fun i => (w i : EuclideanSpace ℝ (Fin d)))

def GeneratesLattice {d : ℕ} (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d)))
    (w : Fin d → Γ) : Prop :=
  ∀ x ∈ Γ, x ∈ closure (Submodule.span ℤ
    (Set.range (fun i => (w i : EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))))

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))),
      IsFullRank Γ →
      ∃ w : Fin d → Γ,
        LinearIndependent ℝ (fun i => (w i : EuclideanSpace ℝ (Fin d))) ∧
        GeneratesLattice Γ w ∧
        (∏ i : Fin d, ‖(w i : EuclideanSpace ℝ (Fin d))‖) ≤
          (C * (d : ℝ)) ^ (C * (d : ℝ)) * LatticeCovolume Γ

end Audit.A3562s9
