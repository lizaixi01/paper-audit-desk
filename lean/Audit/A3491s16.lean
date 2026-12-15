import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s16

noncomputable def absSetR {G : Type*} (S : Set G) : ℝ := (Nat.card S : ℝ)
def sumSet {G : Type*} [AddCommGroup G] (A B : Set G) : Set G := {z | ∃ a ∈ A, ∃ b ∈ B, a + b = z}
noncomputable def Lfun (δ : ℝ) : ℝ := 2 + (⌈Real.log (δ⁻¹)⌉ : ℝ)
def hasControl {G : Type*} [AddCommGroup G] (B : Set G) (Γ : Set (AddChar G ℂ)) (ε : ℝ) : Prop := ∀ x ∈ B, ∀ γ ∈ Γ, ‖1 - γ x‖ ≤ ε
def isSymmetric {G : Type*} [AddCommGroup G] (S : Set G) : Prop := ∀ x ∈ S, -x ∈ S
noncomputable def indR {G : Type*} (S : Set G) (x : G) : ℝ := S.indicator 1 x
noncomputable def innerConv {G : Type*} [AddCommGroup G] [Fintype G] (A1 A2 A3 : Set G) : ℝ := ∑ x : G, ∑ y : G, indR A1 y * indR A2 (x - y) * indR A3 x
def subTranslate {G : Type*} [AddCommGroup G] (A : Set G) (x : G) : Set G := (fun a => a - x) '' A
def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G], ∀ B' B A1 A2 A3 : Set G, ∀ α1 α2 α3 : ℝ,
    B' ⊆ B →
    A1 ⊆ B' →
    A2 ⊆ B →
    A3 ⊆ B →
    α1 = absSetR A1 / absSetR B' →
    α2 = absSetR A2 / absSetR B →
    α3 = absSetR A3 / absSetR B →
    let α : ℝ := (2 : ℝ)⁻¹ * min (((2 : ℝ)^5)⁻¹) (min α1 (min α2 α3));
    absSetR (sumSet B' B \ B) ≤ ((2 : ℝ)^2)⁻¹ * α * absSetR B →
    (innerConv A1 A2 A3 ≥ ((2 : ℝ)^2)⁻¹ * α1 * α2 * α3 * absSetR B * absSetR B' ∨
      ∃ Λ : Set (AddChar G ℂ), Λ.Finite ∧ ∃ d : ℕ, d = Nat.card Λ ∧ (d : ℝ) ≤ (2 : ℝ)^19 * Lfun α * α⁻¹ ∧
        ∀ B'' : Set G, isSymmetric B'' →
          hasControl B'' Λ ((4 * (d : ℝ))⁻¹) →
          absSetR (sumSet (sumSet B'' B'') B \ B) ≤ ((2 : ℝ)^19)⁻¹ * α * absSetR B →
          absSetR (sumSet B'' B' \ B') ≤ ((2 : ℝ)^4)⁻¹ * Real.exp (- (2 : ℝ)^5 * (Lfun α) ^ 2) * absSetR B' →
          ∃ x : G, ∃ i : ℕ, (i = 2 ∨ i = 3) ∧
            absSetR (subTranslate (if i = 2 then A2 else A3) x ∩ B'') ≥
              (1 + ((2 : ℝ)^18)⁻¹) * (if i = 2 then α2 else α3) * absSetR B'')

end Audit.A3491s16
