import Mathlib
import Audit.A10236
import Audit.A10236s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s33

open Audit.A10236 Audit.A10236s33 Matrix Filter
open scoped Topology

variable {n p k : ℕ}

private theorem padding33 (a : p ≤ k) : ∃ P : Design p k, P * Pᵀ = 1 := by
  let P : Design p k := fun i j => if Fin.castLE a i = j then 1 else 0
  refine ⟨P,?_⟩
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.castLE a i)]
  · rw [Matrix.transpose_apply]
    simp [P,Matrix.one_apply,(Fin.castLE_injective a).eq_iff,eq_comm]
  · intro t _ ht
    simp [P,ht.symm]
  · simp

private theorem invert33 (X : Design n p) {t : ℝ} (ht : 0 < t) :
    IsUnit (Xᵀ * X + t • (1 : Design p p)).det := by
  have c : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.PosDef.posSemidef_add c (Matrix.PosDef.one.smul ht)).isUnit

private theorem reduce33 (X : Design n p) (P : Design p k) (hp : P * Pᵀ = 1)
    (y : Col n) {t : ℝ} (ht : 0 < t) :
    P *ᵥ (t • ridge (X*P) y t) = t • ridge X y t := by
  let A := Xᵀ * X + t • (1 : Design p p)
  let B := (X*P)ᵀ * (X*P) + t • (1 : Design k k)
  have eq : A*P = P*B := by
    unfold A B
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,transpose_mul,← Matrix.mul_assoc P,
      ← Matrix.mul_assoc P,hp,Matrix.one_mul,Matrix.mul_assoc]
  have swap : P * B⁻¹ = A⁻¹ * P := by
    calc
      P * B⁻¹ = (A⁻¹ * A) * (P * B⁻¹) := by rw [Matrix.nonsing_inv_mul _ (invert33 X ht),Matrix.one_mul]
      _ = A⁻¹ * ((A * P)*B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * P := by
        rw [eq,Matrix.mul_assoc P,Matrix.mul_nonsing_inv _ (invert33 (X*P) ht),Matrix.mul_one]
  change P *ᵥ (t • (B⁻¹ *ᵥ ((X*P)ᵀ *ᵥ y))) = t • (A⁻¹ *ᵥ (Xᵀ *ᵥ y))
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,swap,transpose_mul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ P Pᵀ,hp,one_mulVec]

theorem solution : Audit.A10236.claim_33 ↔ Audit.A10236s33.claim_1 := by
  have pos : (atTop : Filter ℝ) ⊓ principal {t : ℝ | 0 < t} = atTop :=
    inf_eq_left.mpr (le_principal_iff.mpr (eventually_gt_atTop (0:ℝ)))
  constructor
  · intro h n p X y
    rw [pos]
    let k := p+n+1
    obtain ⟨P,hp⟩ := padding33 (show p ≤ k by unfold k;omega)
    have c : Continuous (fun z : Col k => P *ᵥ z) := by
      apply continuous_pi
      intro i
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
    have t := (c.tendsto _).comp (h n k (by unfold k;omega) (X*P) y)
    have r : P *ᵥ ((X*P)ᵀ *ᵥ y) = Xᵀ *ᵥ y := by
      rw [transpose_mul,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ P Pᵀ,hp,one_mulVec]
    dsimp only [Function.comp_def] at t
    rw [r] at t
    exact t.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => reduce33 X P hp y ht)
  · intro h n p _ X y
    have t := h n p X y
    rw [pos] at t
    exact t

end Sub.S10236s33
