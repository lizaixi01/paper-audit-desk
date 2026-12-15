import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s2

noncomputable def cube (F : Type) [Field F] (n : ℕ) : Set (Fin n → F) :=
  {x | ∀ i, x i = 1 ∨ x i = -1}

def CubeType (F : Type) [Field F] (n : ℕ) :=
  {x : Fin n → F // x ∈ cube F n}

def nontrivialSpace (F : Type) [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) : Prop :=
  Submodule.span F {x : Fin n → F | x ∈ V ∧ x ∈ cube F n} = V

def hyperplane (F : Type) [Field F] [Fintype F] {n : ℕ}
    (V : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F ((Fin n → F) ⧸ V) = 1

noncomputable def grCondition (F : Type) [Field F] [Fintype F] {n : ℕ}
    (V : Submodule F (Fin n → F)) (d : ℝ) : Prop :=
  (2 : ℝ) ^ (d - 1 / (n : ℝ)) <
      (Nat.card {x : CubeType F n // x.val ∈ V} : ℝ) ∧
    (Nat.card {x : CubeType F n // x.val ∈ V} : ℝ) ≤ (2 : ℝ) ^ d

def grassmannian (F : Type) [Field F] [Fintype F] {n : ℕ}
    (V : Submodule F (Fin n → F)) (d : ℝ) : Prop :=
  nontrivialSpace F V ∧ hyperplane F V ∧ grCondition F V d

def spanOutcome (F : Type) [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) (x : Fin n → CubeType F n) : Prop :=
  Submodule.span F (Set.range (fun i => (x i).val)) = V

noncomputable def spanProbability (F : Type) [Field F] [Fintype F] {n : ℕ}
    (V : Submodule F (Fin n → F)) : ℝ :=
  (Nat.card {x : Fin n → CubeType F n // spanOutcome F V x} : ℝ) /
    (Nat.card (Fin n → CubeType F n) : ℝ)

noncomputable def claim_1 : Prop := by
  classical
  exact ∀ (n : ℕ) (hn : 0 < n) (F : Type) [Field F] [Fintype F]
    (hcube : Nat.card (CubeType F n) = 2 ^ n)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1),
    (∑ d ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      ∑ V ∈ Finset.univ.filter
          (fun V : Submodule F (Fin n → F) => grassmannian F V (d : ℝ)),
        if (2 : ℝ) ^ ((d : ℝ) - (n : ℝ)) ≤ α ^ (n : ℝ)
        then spanProbability F V else 0) ≤ (n : ℝ) * α ^ (n : ℝ)

end Audit.A3562s2
