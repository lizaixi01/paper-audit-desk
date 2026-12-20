import Mathlib
import Audit.A2568
import Audit.A2568s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2568s22

open Matrix MvPolynomial
open scoped ComplexOrder

set_option maxHeartbeats 100000 in
theorem psd_bridge {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    A.PosSemidef ↔ Audit.A2568s22.IsHermitianPSDComplex A := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun x => (Complex.nonneg_iff.mp (k x)).1⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun x => Complex.nonneg_iff.mpr ⟨k x,(h.im_star_dotProduct_mulVec_self x).symm⟩⟩

set_option maxHeartbeats 100000 in
theorem eval_bridge {d : ℕ} (A B C0 : Matrix (Fin d) (Fin d) ℂ) (z : Fin 2 → ℂ) :
    eval z (Audit.A2568s22.DeterminantalPolynomial A B C0) = (z 0 • A + z 1 • B + C0).det := by
  unfold Audit.A2568s22.DeterminantalPolynomial
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin 2) ℂ) := Matrix.of fun i j => X 0 * C (A i j) + X 1 * C (B i j) + C (C0 i j)
  change eval z M.det = _
  calc
    _ = ((eval z).mapMatrix M).det := (eval z).map_det M
    _ = _ := by
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply, map_add, map_mul,
        eval_X, eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

set_option maxHeartbeats 100000 in
theorem degree_bridge (q : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.map Complex.ofRealHom q).totalDegree = q.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective q Complex.ofReal_injective]

set_option maxHeartbeats 100000 in
theorem real_bridge (p : MvPolynomial (Fin 2) ℂ) :
    (∀ s, (p.coeff s).im = 0) ↔ ∃ q : MvPolynomial (Fin 2) ℝ, MvPolynomial.map Complex.ofRealHom q = p := by
  constructor
  · intro h
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨s,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    refine ⟨(p.coeff s).re,?_⟩
    apply Complex.ext
    · rfl
    · exact (h s).symm
  · rintro ⟨q,rfl⟩ s
    rw [MvPolynomial.coeff_map]; rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2568.claim_22 ↔ Audit.A2568s22.claim_1 := by
  unfold Audit.A2568.claim_22 Audit.A2568s22.claim_1 Audit.A2568.pencilRep Audit.A2568.realStable Audit.A2568s22.RealStableBivariate
  constructor
  · intro h d p hp hd
    obtain ⟨q,rfl⟩ := (real_bridge p).mp hp.2
    have hs : ∀ z : Fin 2 → ℂ, Audit.A2568.upper z → eval₂ Complex.ofRealHom z q ≠ 0 := by
      intro z hz; rw [eval₂_eq_eval_map]; exact hp.1 z hz
    rw [degree_bridge] at hd
    obtain ⟨A,B,C0,hA,hB,hC,s,hsign,hpoly⟩ := h q d hs hd
    refine ⟨A,B,C0,(psd_bridge _).mp hA,(psd_bridge _).mp hB,hC,?_⟩
    rcases hsign with rfl|rfl
    · left; apply MvPolynomial.funext; intro z
      rw [← eval₂_eq_eval_map, eval_bridge, hpoly, one_mul]
    · right; apply MvPolynomial.funext; intro z
      rw [← eval₂_eq_eval_map, map_neg, eval_bridge, hpoly, neg_one_mul]
  · intro h q d hq hd
    let p := MvPolynomial.map Complex.ofRealHom q
    have hp : (∀ z : Fin 2 → ℂ, (∀ i, 0 < (z i).im) → eval z p ≠ 0) ∧ ∀ s, (p.coeff s).im = 0 := by
      refine ⟨?_,(real_bridge p).mpr ⟨q,rfl⟩⟩
      intro z hz; rw [← eval₂_eq_eval_map]; exact hq z hz
    have hdp : p.totalDegree = d := (degree_bridge q).trans hd
    obtain ⟨A,B,C0,hA,hB,hC,he⟩ := h d p hp hdp
    refine ⟨A,B,C0,(psd_bridge _).mpr hA,(psd_bridge _).mpr hB,hC,?_⟩
    rcases he with he|he
    · refine ⟨1,Or.inl rfl,fun z => ?_⟩
      rw [eval₂_eq_eval_map,show MvPolynomial.map Complex.ofRealHom q = p from rfl,he,eval_bridge,one_mul]
    · refine ⟨-1,Or.inr rfl,fun z => ?_⟩
      rw [eval₂_eq_eval_map,show MvPolynomial.map Complex.ofRealHom q = p from rfl,he,map_neg,eval_bridge,neg_one_mul]

end Sub.S2568s22
