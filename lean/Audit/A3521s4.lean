import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s4

def IsKSunflower {α : Type*} (k : ℕ) (sub : Finset (Set α)) : Prop :=
  sub.card = k ∧ ∃ core : Set α, ∀ a ∈ sub, ∀ b ∈ sub, a ≠ b → a ∩ b = core

def IsKSunflowerFree {α : Type*} (k : ℕ) (fam : Finset (Set α)) : Prop :=
  ∀ sub : Finset (Set α), sub ⊆ fam → ¬ IsKSunflower k sub

noncomputable def F (k n : ℕ) : ℕ :=
  sSup ({m : ℕ | ∃ fam : Finset (Set (Fin n)), IsKSunflowerFree k fam ∧ fam.card = m} : Set ℕ)

noncomputable def mu_3_S : ℝ :=
  Filter.limsup (fun n : ℕ => (F 3 n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop

def claim_1 : Prop :=
  mu_3_S ≤ (3 : ℝ) / Real.rpow (2 : ℝ) ((2 : ℝ) / 3)

end Audit.A3521s4
