import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10338s1

open Classical

noncomputable def charFun {α : Type _} (S : Set α) : α → ℝ :=
  fun x => if x ∈ S then (1 : ℝ) else 0

noncomputable def A_k (n k : ℕ) : Finset (Fin k → ↥(Finset.Icc (1 : ℕ) n)) :=
  Finset.univ.filter Function.Injective

def T_coset (n k : ℕ) (α β : Fin k → ↥(Finset.Icc (1 : ℕ) n)) :
    Set (Equiv.Perm ↥(Finset.Icc (1 : ℕ) n)) :=
  { π | ∀ i : Fin k, π (α i) = β i }

def IsKCoset (n k : ℕ) (C : Set (Equiv.Perm ↥(Finset.Icc (1 : ℕ) n))) : Prop :=
  ∃ α ∈ A_k n k, ∃ β ∈ A_k n k, C = T_coset n k α β

noncomputable def V_k (n k : ℕ) : Submodule ℝ (Equiv.Perm ↥(Finset.Icc (1 : ℕ) n) → ℝ) :=
  Submodule.span ℝ
    { g : Equiv.Perm ↥(Finset.Icc (1 : ℕ) n) → ℝ |
      ∃ C : Set (Equiv.Perm ↥(Finset.Icc (1 : ℕ) n)), IsKCoset n k C ∧ g = charFun C }

def claim_1 : Prop :=
  ∀ (n k : ℕ) (f : Equiv.Perm ↥(Finset.Icc (1 : ℕ) n) → ℝ),
    f ∈ V_k n k →
    (∀ π, 0 ≤ f π) →
    (∃ b : (Fin k → ↥(Finset.Icc (1 : ℕ) n)) → (Fin k → ↥(Finset.Icc (1 : ℕ) n)) → ℝ,
      (∀ α ∈ A_k n k, ∀ β ∈ A_k n k, 0 ≤ b α β) ∧
      f = Finset.sum (A_k n k) (fun α =>
        Finset.sum (A_k n k) (fun β =>
          b α β • charFun (T_coset n k α β)))) ∧
    ((∀ π, f π = 0 ∨ f π = 1) →
      ∃ F : Set (Set (Equiv.Perm ↥(Finset.Icc (1 : ℕ) n))),
        (∀ C ∈ F, IsKCoset n k C) ∧
        F.Pairwise Disjoint ∧
        f = charFun (Set.sUnion F))

end Audit.A10338s1
