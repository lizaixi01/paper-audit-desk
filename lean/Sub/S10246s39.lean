import Mathlib
import Audit.A10246
import Audit.A10246s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s39

open Audit.A10246 Audit.A10246s39 Matrix

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem matrixOf {n : ℕ} (H : MetricH n) :
    ∃ A : Square n, A.transpose = A ∧ A.PosDef ∧
      ∀ x y, H.b x y = dotProduct x (A.mulVec y) := by
  let e := Pi.basisFun ℝ (Fin n)
  let A : Square n := Matrix.of (fun i j => H.b (e i) (e j))
  have sym : A.transpose = A := by
    ext i j
    exact H.sym _ _
  have expand (x y : Vec n) : H.b x y = ∑ i, y i * H.b x (e i) := by
    let p : Vec n →ₗ[ℝ] ℝ := {
      toFun := H.b x
      map_add' := by intro u v; simpa using H.linear x u v 1 1
      map_smul' := by intro t u; simpa using H.linear x u u t 0 }
    have hv : ∑ i, y i • e i = y := by
      simpa only [e, Pi.basisFun_repr] using e.sum_repr y
    calc
      H.b x y = p (∑ i, y i • e i) := congrArg p hv.symm
      _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul p (y i) (e i)
  have form (x y : Vec n) : H.b x y = dotProduct x (A.mulVec y) := by
    rw [H.sym,expand]
    refine Finset.sum_congr rfl ?_
    intro i _
    apply congrArg (fun z => x i * z)
    rw [H.sym,expand]
    exact Finset.sum_congr rfl fun j _ => mul_comm (y j) (H.b (e i) (e j))
  refine ⟨A,sym,PosDef.of_dotProduct_mulVec_pos ?_ ?_,form⟩
  · exact (conjTranspose_eq_transpose_of_trivial A).trans sym
  · intro x hx
    simpa only [star_trivial,← form] using H.definite x hx

private theorem metricOf {n : ℕ} (A : Square n) (ht : A.transpose = A) (hp : A.PosDef) :
    ∃ H : MetricH n, ∀ x y, H.b x y = dotProduct x (A.mulVec y) := by
  refine ⟨⟨fun x y => dotProduct x (A.mulVec y),?_,?_,?_⟩,fun _ _ => rfl⟩
  · intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  · intro x y z a d
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  · intro x hx
    simpa only [star_trivial] using hp.dotProduct_mulVec_pos hx


private theorem pos_iff {n : ℕ} (A : Square n) : isPosDef n A ↔ A.PosDef := by
  constructor
  · rintro ⟨h,t⟩
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · exact (conjTranspose_eq_transpose_of_trivial _).trans h
    · intro x hx
      rw [star_trivial]
      exact t x hx
  · intro h
    refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans h.isHermitian,?_⟩
    intro x hx
    have w := h.dotProduct_mulVec_pos hx
    rw [star_trivial] at w
    exact w

theorem solution : Audit.A10246.claim_39 ↔ Audit.A10246s39.claim_1 := by
  constructor
  · intro h n g b A hs ha
    have hp := ((pos_iff _).mp ha).inv
    obtain ⟨H,t⟩ := metricOf A⁻¹ ((pos_iff _).mpr hp).1 hp
    change (g ⬝ᵥ (A⁻¹ *ᵥ b)) ^ 2 / (b ⬝ᵥ (A⁻¹ *ᵥ b)) - (g ⬝ᵥ (A⁻¹ *ᵥ g)) ≤ 0 ∧
      (g ⬝ᵥ (A⁻¹ *ᵥ g)) * (b ⬝ᵥ (A⁻¹ *ᵥ b)) ≥ (g ⬝ᵥ (A⁻¹ *ᵥ b))^2
    by_cases hb : b = 0
    · have hq : 0 ≤ g ⬝ᵥ (A⁻¹ *ᵥ g) := by rw [←t]; exact diagH H g
      simp [hb,hq]
    rw [←t,←t,←t]
    have hb' := H.definite b hb
    have le := h n H g b hb'
    exact ⟨le,(div_le_iff₀ hb').mp (sub_nonpos.mp le)⟩
  · intro h n H x y hy
    obtain ⟨A,ht,hp,hform⟩ := matrixOf H
    have ha := (pos_iff _).mpr hp.inv
    have w := (h n x y A⁻¹ ha.1 ha).1
    change (x ⬝ᵥ (A⁻¹⁻¹ *ᵥ y))^2 / (y ⬝ᵥ (A⁻¹⁻¹ *ᵥ y)) - (x ⬝ᵥ (A⁻¹⁻¹ *ᵥ x)) ≤ 0 at w
    rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')] at w
    simpa only [hform] using w

end Sub.S10246s39
