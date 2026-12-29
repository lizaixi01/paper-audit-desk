import Mathlib
import Audit.A2568
import Audit.A2568s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2568s1

open Audit.A2568 Audit.A2568s1 Matrix
open scoped ComplexOrder

private theorem signs {d : ℕ} (B : Mat d) : B.PosSemidef ↔ psdHermitian B := by
  rw [posSemidef_iff_dotProduct_mulVec,psdHermitian]
  apply and_congr_right
  intro hb
  apply forall_congr'
  intro v
  exact Complex.nonneg_iff.trans (and_iff_left (hb.im_star_dotProduct_mulVec_self v).symm)

private theorem evaluated {d m : ℕ} (A : Fin m → Mat d) (z : Fin m → ℂ) :
    MvPolynomial.eval z (detSumPoly d m A) = det (∑ i, z i • A i) := by
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℂ) :=
    Matrix.of fun j k => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i j k)
  change (MvPolynomial.eval z) (det M) = _
  rw [RingHom.map_det]
  apply congrArg det
  ext i j
  change (MvPolynomial.eval z) (∑ k, MvPolynomial.X k * MvPolynomial.C (A k i j)) =
    (∑ k, z k • A k) i j
  rw [map_sum,Matrix.sum_apply]
  simp only [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,Matrix.smul_apply,smul_eq_mul]

theorem solution : Audit.A2568.claim_1 ↔ Audit.A2568s1.claim_1 := by
  constructor
  · intro h d m A ha
    obtain ⟨⟨p,hp⟩,hs⟩ := h m d A (fun i => (signs _).mpr (ha i))
    refine ⟨?_,p,?_⟩
    · intro z hz
      rw [evaluated]
      exact hs z hz
    · apply MvPolynomial.funext
      intro z
      rw [MvPolynomial.eval_map,evaluated]
      exact hp z
  · intro h m d A ha
    obtain ⟨hs,p,hp⟩ := h d m A (fun i => (signs _).mp (ha i))
    refine ⟨⟨p,?_⟩,?_⟩
    · intro z
      rw [← MvPolynomial.eval_map, hp, evaluated]
    · intro z hz
      rw [← evaluated]
      exact hs z hz

end Sub.S2568s1
