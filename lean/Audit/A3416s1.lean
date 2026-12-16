import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3416s1

noncomputable def dimF (F E : Type*) [Field F] [Field E] [Algebra F E] (S : Set E) : ℕ :=
  Module.finrank F (Submodule.span F S)
def dualCode {E : Type*} [Field E] {n : ℕ} (C : Submodule E (Fin n → E)) : Set (Fin n → E) :=
  {x | ∀ c ∈ C, ∑ i, x i * c i = 0}
def IsScalarLinearMDSCode {E : Type*} [Field E] {n : ℕ} (C : Submodule E (Fin n → E)) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ Module.finrank E C = k ∧ ∀ S : Finset (Fin n), S.card = k →
    Function.Injective (fun c : C => fun j : S => (c : Fin n → E) j.val)
def HasRepairScheme {n : ℕ} (F E : Type*) [Field F] [Field E] (C : Submodule E (Fin n → E))
    (R : Finset (Fin n)) (i : Fin n) (b : ℕ) : Prop :=
  ∃ t : Fin n → ℕ, (∑ j ∈ R, t j) = b ∧ (∀ j ∉ R, t j = 0) ∧
    ∃ dl : ∀ j, E → (Fin (t j) → F), ∃ rec : (∀ j, Fin (t j) → F) → E,
      ∀ c ∈ C, rec (fun j => dl j (c j)) = c i
def HasLinearRepairScheme {n : ℕ} (F E : Type*) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)) (R : Finset (Fin n)) (i : Fin n) (b : ℕ) : Prop :=
  ∃ t : Fin n → ℕ, (∑ j ∈ R, t j) = b ∧ (∀ j ∉ R, t j = 0) ∧
    ∃ dl : ∀ j, E →ₗ[F] (Fin (t j) → F), ∃ rec : (∀ j, Fin (t j) → F) →ₗ[F] E,
      ∀ c ∈ C, rec (fun j => dl j (c j)) = c i
noncomputable def repairBandwidth {n : ℕ} (F E : Type*) [Field F] [Field E] (C : Submodule E (Fin n → E))
    (R : Finset (Fin n)) (i : Fin n) : ℕ := by
  classical
  exact if h : ∃ b, HasRepairScheme F E C R i b then Nat.find h else 0
def claim_1 : Prop :=
  ∀ (n l b : ℕ) (i : Fin n) (F E : Type*) [Field F] [Field E] [Algebra F E]
    (C : Submodule E (Fin n → E)), Module.finrank F E = l → IsScalarLinearMDSCode C →
    ((∃ b', HasLinearRepairScheme F E C (Finset.univ \ {i}) i b' ∧
      repairBandwidth F E C (Finset.univ \ {i}) i ≤ b) ↔
    (∃ P : Finset (Fin n → E), (∀ x ∈ P, x ∈ dualCode C) ∧ P.card = l ∧
      dimF F E ((fun x => x i) '' (P : Set (Fin n → E))) = l ∧
      b ≥ ∑ j ∈ Finset.univ \ {i}, dimF F E ((fun x => x j) '' (P : Set (Fin n → E)))))

end Audit.A3416s1
