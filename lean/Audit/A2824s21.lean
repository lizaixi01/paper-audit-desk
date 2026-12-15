import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s21

def Cone {X : Type*} [MetricSpace X] (x v : X) : Set X :=
  {y | dist x v + dist v y = dist x y}

def ConesAt {X : Type*} [MetricSpace X] (v : X) : Set (Set X) :=
  (fun x => Cone x v) '' Set.univ

def Aset {X : Type*} [MetricSpace X] (f : X → ℝ) : Set (X × X) :=
  {p | f p.1 + f p.2 = dist p.1 p.2}

def Admissible {X : Type*} [MetricSpace X] (A : Set (X × X)) : Prop :=
  ∃ f : X → ℝ,
    (∀ x y : X, dist x y ≤ f x + f y) ∧
    (∀ x : X, ∃ y : X, f x + f y = dist x y) ∧
    A = Aset f

def DirSpace {X : Type*} [MetricSpace X] (A : Set (X × X)) : Submodule ℝ (X → ℝ) where
  carrier := {g | ∀ p ∈ A, g p.1 + g p.2 = 0}
  add_mem' := by
    intro a b ha hb p hp
    have h1 := ha p hp
    have h2 := hb p hp
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro p _
    simp
  smul_mem' := by
    intro c a ha p hp
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, ha p hp, mul_zero]

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] (v : X),
    (ConesAt v).Finite →
    Admissible (Aset (fun x => dist x v)) ∧
    (∀ A : Set (X × X),
      Admissible A →
      A ⊆ Aset (fun x => dist x v) →
      2 * Module.rank ℝ (DirSpace A) ≤ ((Set.ncard (ConesAt v) : ℕ) : Cardinal)) ∧
    Cardinal.mk {A : Set (X × X) // Admissible A ∧ A ⊆ Aset (fun x => dist x v) ∧ Module.rank ℝ (DirSpace A) = 1} ≤
      (((2 ^ (Set.ncard (ConesAt v) - 1) - 1 : ℕ)) : Cardinal)

end Audit.A2824s21
