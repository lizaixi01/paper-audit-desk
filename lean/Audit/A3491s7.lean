import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s7

open Classical in
noncomputable def paperChar (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ)
    (γ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * γ x

open Classical in
noncomputable def paperL1 (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℂ) : ℝ :=
  ∑ x : G, ‖f x‖

open Classical in
noncomputable def paperInd (G : Type) (S : Set G) : G → ℂ :=
  fun x => if x ∈ S then 1 else 0

def paperControl (G : Type) [AddCommGroup G] (ε : ℝ) (B : Set G)
    (Γ : Set (AddChar G ℂ)) : Prop :=
  ∀ x ∈ B, ∀ γ ∈ Γ, ‖(1 : ℂ) - γ x‖ ≤ ε

def paperSymm (G : Type) [AddCommGroup G] (B : Set G) : Prop :=
  ∀ x ∈ B, -x ∈ B

noncomputable def paperLcal (δ : ℝ) : ℝ :=
  2 + (Int.ceil (Real.log (1 / δ)) : ℝ)

def paperSum2 (G : Type) [AddCommGroup G] (B : Set G) : Set G :=
  {y | ∃ b₁ ∈ B, ∃ b₂ ∈ B, y = b₁ + b₂}

def paperSumset (G : Type) [AddCommGroup G] (B C : Set G) : Set G :=
  {y | ∃ b ∈ B, ∃ c ∈ C, y = b + c}

def paperTransInter (G : Type) [AddCommGroup G] (A : Set G) (x : G) (B : Set G) : Set G :=
  {y ∈ B | y + x ∈ A}

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)],
    ∀ (B B' A : Set G) (f : G → ℂ) (ν : ℝ),
      let N : ℝ := (Fintype.card G : ℝ)
      let α : ℝ := (A.ncard : ℝ) / (B.ncard : ℝ)
      A ⊆ B →
      (∀ x ∉ B', f x = 0) →
      (∀ x, (f x).im = 0) →
      (∀ x, -1 ≤ (f x).re ∧ (f x).re ≤ 1) →
      (∑ γ : AddChar G ℂ,
          ‖paperChar G f γ‖
            * ‖paperChar G (fun x => paperInd G A x - (α : ℂ) * paperInd G B x) γ‖ ^ 2)
        = ν * α * paperL1 G f * (A.ncard : ℝ) * N →
      ∃ Λ : Finset (AddChar G ℂ),
        (Λ.card : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) * paperLcal (paperL1 G f / (B.ncard : ℝ))
          * (ν * α)⁻¹ ∧
        ∀ B'' : Set G,
          paperSymm G B'' →
          paperControl G ((4 * (Λ.card : ℝ))⁻¹) B'' (↑Λ : Set (AddChar G ℂ)) →
          ((paperSumset G (paperSum2 G B'') B \ B).ncard : ℝ)
            ≤ (2 : ℝ) ^ (-(17 : ℤ)) * ν * α * (B.ncard : ℝ) →
          ((paperSumset G B'' B' \ B').ncard : ℝ)
            ≤ (2 : ℝ) ^ (-(4 : ℤ))
              * Real.exp (-((2 : ℝ) ^ (4 : ℕ)) * paperLcal (paperL1 G f / (B.ncard : ℝ))
                * paperLcal (ν * α)) * (B'.ncard : ℝ) →
          ∃ x : G,
            ((paperTransInter G A x B'').ncard : ℝ)
              ≥ (1 + (2 : ℝ) ^ (-(16 : ℤ)) * ν) * α * (B''.ncard : ℝ)

end Audit.A3491s7
