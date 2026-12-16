import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s17

noncomputable def Lfun (δ : ℝ) : ℝ :=
  2 + (⌈Real.log δ⁻¹⌉₊ : ℝ)

noncomputable def freqSet {G : Type} [AddCommGroup G] (B : Set G) : Set (AddChar G ℂ) :=
  {γ | ∀ x ∈ B, γ x = 1}

noncomputable def rankOf {G : Type} [AddCommGroup G] (q : ℕ) (B : Set G) : ℕ :=
  Nat.log q (freqSet B).ncard

noncomputable def IsBohr {G : Type} [AddCommGroup G] (B : Set G) : Prop :=
  ∃ Γ : Set (AddChar G ℂ), B = {x : G | ∀ γ ∈ Γ, γ x = 1}

noncomputable def inner123 {G : Type} [AddCommGroup G] (A1 A2 A3 : Set G) : ℝ :=
  ({t : G × G × G | t.1 ∈ A1 ∧ t.2.1 ∈ A2 ∧ t.2.2 ∈ A3 ∧ t.1 + t.2.1 = t.2.2}.ncard : ℝ)

noncomputable def translateSet {G : Type} [AddCommGroup G] (x : G) (A : Set G) : Set G :=
  (fun y => y - x) '' A

noncomputable def claim_1 : Prop :=
  ∃ K0 C ε : ℝ, 0 < K0 ∧ 0 < C ∧ 0 < ε ∧
    ∀ (q : ℕ) (K : Type) [Field K] [Fintype K],
      (∃ ℓ : ℕ, Nat.Prime ℓ ∧ Odd ℓ ∧ ∃ k : ℕ, 0 < k ∧ q = ℓ ^ k) →
      Fintype.card K = q →
      ∀ (n : ℕ) (p : Polynomial K), Irreducible p → p.degree = n →
      ∀ B : Set (Polynomial K ⧸ Ideal.span {p}), IsBohr B →
      ∀ A1 A2 A3 : Set (Polynomial K ⧸ Ideal.span {p}),
        A1 ⊆ B → A2 ⊆ B → A3 ⊆ B →
        let α1 : ℝ := (A1.ncard : ℝ) / (B.ncard : ℝ)
        let α2 : ℝ := (A2.ncard : ℝ) / (B.ncard : ℝ)
        let α3 : ℝ := (A3.ncard : ℝ) / (B.ncard : ℝ)
        let α : ℝ := min α1 (min α2 α3)
        inner123 A1 A2 A3 ≥ K0 * (α1 * α2 * α3 * (B.ncard : ℝ) ^ 2) ∨
        ∃ B' : Set (Polynomial K ⧸ Ideal.span {p}),
          IsBohr B' ∧ B' ⊆ B ∧
          (rankOf q B' : ℝ) ≤ (rankOf q B : ℝ) + C * (Lfun α / α) ∧
          ∃ x : Polynomial K ⧸ Ideal.span {p}, ∃ i : ℕ,
            (i = 2 ∨ i = 3) ∧
            (((translateSet x (if i = 2 then A2 else A3)) ∩ B').ncard : ℝ) ≥
              (1 + ε) * (if i = 2 then α2 else α3) * (B'.ncard : ℝ)

end Audit.A3491s17
