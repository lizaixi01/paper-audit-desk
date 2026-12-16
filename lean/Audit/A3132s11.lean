import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s11

def cntPart {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  Multiset.count i p.parts

def symmPart {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, i ^ (cntPart p i) * (cntPart p i).factorial

def diagEmb (d n : ℕ) (γ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (d * n)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin d)) γ).trans finProdFinEquiv)

theorem diagEmb_one (d n : ℕ) : diagEmb d n (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ y, finProdFinEquiv y = x :=
    ⟨finProdFinEquiv.symm x, finProdFinEquiv.apply_symm_apply x⟩
  simp [diagEmb]

theorem diagEmb_mul (d n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    diagEmb d n (γ * δ) = diagEmb d n γ * diagEmb d n δ := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ y, finProdFinEquiv y = x :=
    ⟨finProdFinEquiv.symm x, finProdFinEquiv.apply_symm_apply x⟩
  simp [diagEmb, Equiv.Perm.mul_apply]

def noncolSetoid (d n : ℕ) : Setoid (Equiv.Perm (Fin (d * n))) where
  r a b := ∃ γ₁ γ₂ : Equiv.Perm (Fin n),
    b = diagEmb d n γ₁ * a * diagEmb d n γ₂
  iseqv :=
    { refl := by
        intro a
        exact ⟨1, 1, by simp [diagEmb_one]⟩
      symm := by
        intro a b h
        obtain ⟨γ₁, γ₂, hγ⟩ := h
        have h₁ : diagEmb d n γ₁⁻¹ * diagEmb d n γ₁ = 1 := by
          rw [← diagEmb_mul]
          simp [diagEmb_one]
        have h₂ : diagEmb d n γ₂⁻¹ * diagEmb d n γ₂ = 1 := by
          rw [← diagEmb_mul]
          simp [diagEmb_one]
        have e₁ : diagEmb d n γ₁⁻¹ = (diagEmb d n γ₁)⁻¹ :=
          eq_inv_of_mul_eq_one_left h₁
        have e₂ : diagEmb d n γ₂⁻¹ = (diagEmb d n γ₂)⁻¹ :=
          eq_inv_of_mul_eq_one_left h₂
        refine ⟨γ₁⁻¹, γ₂⁻¹, ?_⟩
        rw [hγ, e₁, e₂]
        group
      trans := by
        intro a b c hab hbc
        obtain ⟨γ₁, γ₂, h₁⟩ := hab
        obtain ⟨δ₁, δ₂, h₂⟩ := hbc
        refine ⟨δ₁ * γ₁, γ₂ * δ₂, ?_⟩
        rw [h₂, h₁, diagEmb_mul, diagEmb_mul]
        group }

noncomputable def zdNoncol (d n : ℕ) : ℕ :=
  Nat.card (Quotient (noncolSetoid d n))

def claim_1 : Prop :=
  ∀ (d n N : ℕ), 2 ≤ d → n < N →
    (zdNoncol d n : ℚ) =
      (∑ p : Nat.Partition n,
        (1 / (symmPart p : ℚ) ^ 2) *
          ((∏ i ∈ Finset.Icc 1 n,
            i ^ (d * cntPart p i) * (d * cntPart p i).factorial : ℕ) : ℚ)) ∧
    (zdNoncol d n : ℚ) =
      ∑ p : Nat.Partition n,
        ∏ i ∈ Finset.Icc 1 n,
          ((i : ℚ) ^ ((d - 2) * cntPart p i) *
            ((d * cntPart p i).factorial : ℚ) /
            ((cntPart p i).factorial : ℚ) ^ 2)

end Audit.A3132s11
