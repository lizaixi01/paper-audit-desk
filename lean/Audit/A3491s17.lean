import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s17

noncomputable def tripleCount {G : Type} [AddCommGroup G] (A₁ A₂ A₃ : Set G) : ℕ :=
  {t : G × G × G | t.1 ∈ A₁ ∧ t.2.1 ∈ A₂ ∧ t.2.2 ∈ A₃ ∧ t.1 + t.2.1 = t.2.2}.ncard

def translateSet {G : Type} [AddCommGroup G] (A : Set G) (x : G) : Set G :=
  {y : G | y + x ∈ A}

noncomputable def levelAlpha (a : ℝ) : ℝ :=
  2 + ⌈Real.log (1 / a)⌉

noncomputable def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (Bohr : Set G → Prop) (rk : Set G → ℕ)
    (B : Set G) (hBohr : Bohr B)
    (A₁ A₂ A₃ : Set G)
    (hA₁ : A₁ ⊆ B) (hA₂ : A₂ ⊆ B) (hA₃ : A₃ ⊆ B)
    (hB : B.Nonempty) (hA₁ne : A₁.Nonempty) (hA₂ne : A₂.Nonempty) (hA₃ne : A₃.Nonempty),
    let alpha₁ : ℝ := (A₁.ncard : ℝ) / (B.ncard : ℝ)
    let alpha₂ : ℝ := (A₂.ncard : ℝ) / (B.ncard : ℝ)
    let alpha₃ : ℝ := (A₃.ncard : ℝ) / (B.ncard : ℝ)
    let alpha : ℝ := min alpha₁ (min alpha₂ alpha₃)
    (∃ K : ℝ, 0 < K ∧
      (tripleCount A₁ A₂ A₃ : ℝ) ≥ K * alpha₁ * alpha₂ * alpha₃ * (B.ncard : ℝ) ^ 2) ∨
    (∃ (B' : Set G) (C epsilon : ℝ),
      Bohr B' ∧ B' ⊆ B ∧ 0 ≤ C ∧ 0 < epsilon ∧
      (rk B' : ℝ) ≤ (rk B : ℝ) + C * levelAlpha alpha / alpha ∧
      ∃ x : G,
        (((translateSet A₂ x ∩ B').ncard : ℝ) ≥ (1 + epsilon) * alpha₂ * (B'.ncard : ℝ)) ∨
        (((translateSet A₃ x ∩ B').ncard : ℝ) ≥ (1 + epsilon) * alpha₃ * (B'.ncard : ℝ)))

end Audit.A3491s17
