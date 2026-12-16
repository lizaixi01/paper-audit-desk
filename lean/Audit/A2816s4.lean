import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s4

noncomputable def scalarSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℝ) :=
  (Units.map (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)).toMonoidHom).range

instance scalarSubgroup_normal (n : ℕ) : (scalarSubgroup n).Normal where
  conj_mem a ha g := by
    rcases ha with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    apply Units.ext
    simp [Units.val_mul, Algebra.commutes, mul_assoc]

abbrev PGL (n : ℕ) : Type := GL (Fin n) ℝ ⧸ scalarSubgroup n

abbrev PP (n : ℕ) : Type := Projectivization ℝ (Fin n → ℝ)

noncomputable def glActVec {n : ℕ} (g : GL (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.mulVec g.1 v

lemma glActVec_ne_zero {n : ℕ} (g : GL (Fin n) ℝ) {v : Fin n → ℝ} (hv : v ≠ 0) :
    glActVec g v ≠ 0 := by
  intro h
  apply hv
  have h1 : Matrix.mulVec (g⁻¹).1 (Matrix.mulVec g.1 v) = 0 := by
    change Matrix.mulVec (g⁻¹).1 (glActVec g v) = 0
    simp [h]
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at h1
  exact h1

noncomputable def glActPP {n : ℕ} (g : GL (Fin n) ℝ) (x : PP n) : PP n :=
  Quotient.liftOn x
    (fun v => Projectivization.mk ℝ (glActVec g v.1) (glActVec_ne_zero g v.2))
    (by
      intro a b hab
      rcases hab with ⟨c, hc⟩
      have hc' : c.1 • b.1 = a.1 := hc
      apply Quotient.sound
      refine ⟨c, ?_⟩
      change c.1 • Matrix.mulVec g.1 b.1 = Matrix.mulVec g.1 a.1
      rw [← hc', Matrix.mulVec_smul])

noncomputable def pglAct {n : ℕ} (g : PGL n) (x : PP n) : PP n :=
  Quotient.liftOn g
    (fun g0 => glActPP g0 x)
    (by
      intro a b hab
      have hmem : a⁻¹ * b ∈ scalarSubgroup n := (QuotientGroup.leftRel_apply).mp hab
      rcases hmem with ⟨c, hc⟩
      have hc1 : (a⁻¹ * b).1 = c.1 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← hc]
        simp [Algebra.algebraMap_eq_smul_one]
      have hba : b.1 = a.1 * (c.1 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        have h1 : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
        have h2 := congrArg Units.val h1
        rw [Units.val_mul, hc1] at h2
        exact h2.symm
      induction x using Quotient.ind with
      | _ v =>
        apply Quotient.sound
        refine ⟨c⁻¹, ?_⟩
        have hsmul : Matrix.mulVec (c.1 • (1 : Matrix (Fin n) (Fin n) ℝ)) v.1 = c.1 • v.1 := by
          ext j
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
        change c⁻¹.1 • Matrix.mulVec b.1 v.1 = Matrix.mulVec a.1 v.1
        rw [hba, ← Matrix.mulVec_mulVec, hsmul, Matrix.mulVec_smul, smul_smul, Units.inv_mul, one_smul])

def isProjectiveConvex (n : ℕ) (C : Set (PP n)) : Prop :=
  ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ,
    f ≠ 0 ∧
    (∀ x ∈ C, ∃ v : Fin n → ℝ, ∃ hv : v ≠ 0, Projectivization.mk ℝ v hv = x ∧ f v ≠ 0) ∧
    Convex ℝ { v : Fin n → ℝ | f v = 1 ∧ ∃ hv : v ≠ 0, Projectivization.mk ℝ v hv ∈ C }

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (Gamma : Subgroup (PGL n)),
    DiscreteTopology Gamma →
  ∀ (C : Set (PP n)),
    (∀ γ ∈ Gamma, ∀ x ∈ C, pglAct γ x ∈ C) →
    isProjectiveConvex n C →
    (∀ K : Set (PP n), K ⊆ C → IsCompact K →
      Set.Finite { γ : Gamma | (K ∩ (fun x => pglAct γ.1 x) '' K).Nonempty }) →
    (∃ D : Set (PP n), D ⊆ C ∧ IsCompact D ∧
      C = ⋃ γ : Gamma, (fun x => pglAct γ.1 x) '' D) →
    IsClosed (closure C \ C)

end Audit.A2816s4
