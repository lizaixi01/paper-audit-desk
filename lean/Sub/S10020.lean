import Audit.A2678
import Audit.A2678s23
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Complex.Order
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10020

open Audit.A2678 Audit.A2678s23 Matrix
open scoped ComplexOrder ComplexConjugate

theorem psdRe {n : ℕ} (M : Mat n) : M.PosSemidef ↔ IsPosSemidefMat M := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    exact ⟨h.1, fun v => (Complex.nonneg_iff.mp (h.2 v)).1⟩
  · intro h
    exact ⟨h.1, fun v => Complex.nonneg_iff.mpr ⟨h.2 v,
      (Matrix.IsHermitian.im_star_dotProduct_mulVec_self h.1 v).symm⟩⟩

theorem pdRe {n : ℕ} (M : Mat n) : M.PosDef ↔ IsPosDefMat M := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h
    exact ⟨h.1, fun v hv => (Complex.pos_iff.mp (h.2 hv)).1⟩
  · intro h
    exact ⟨h.1, fun {v} hv => Complex.pos_iff.mpr ⟨h.2 v hv,
      (Matrix.IsHermitian.im_star_dotProduct_mulVec_self h.1 v).symm⟩⟩

theorem recoverReal {p : MvPolynomial (Fin 2) ℂ} (hp : IsRealStableBivariate p) :
    ∃ q : Multi 2, MvPolynomial.map Complex.ofRealHom q = p := by
  have heq : MvPolynomial.map (starRingEnd ℂ) p = p := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun a : ℝ => (a : ℂ)))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz
    choose a ha using (fun i => hz i (Set.mem_univ i))
    have ez : (fun i => (a i : ℂ)) = z := funext ha
    subst z
    have h := MvPolynomial.map_eval (starRingEnd ℂ) (fun i => (a i : ℂ)) p
    have hc : (starRingEnd ℂ) ∘ (fun i => (a i : ℂ)) = (fun i => (a i : ℂ)) := by
      funext i
      exact Complex.conj_ofReal _
    rw [hc] at h
    rw [← h]
    apply Complex.ext
    · rfl
    · change -(MvPolynomial.eval (fun i => (a i : ℂ)) p).im = _
      rw [hp.1 a, neg_zero]
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro y hy
  obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
  have hc := congrArg (fun q : MvPolynomial (Fin 2) ℂ => q.coeff m) heq
  change (MvPolynomial.map (starRingEnd ℂ) p).coeff m = p.coeff m at hc
  rw [MvPolynomial.coeff_map] at hc
  refine ⟨(p.coeff m).re, Complex.ext rfl ?_⟩
  have hi : -(p.coeff m).im = (p.coeff m).im := congrArg Complex.im hc
  change 0 = (p.coeff m).im
  linarith

theorem degComplex (q : Multi 2) :
    (MvPolynomial.map Complex.ofRealHom q).totalDegree = q.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective q
    (show Function.Injective Complex.ofRealHom from Complex.ofReal_injective)]

theorem stableReal (q : Multi 2) :
    IsRealStableBivariate (MvPolynomial.map Complex.ofRealHom q) ↔ realStable q := by
  constructor
  · intro h z hz
    rw [← MvPolynomial.eval_map]
    exact h.2 z hz
  · intro h
    constructor
    · intro a
      have he := MvPolynomial.map_eval Complex.ofRealHom a q
      change (MvPolynomial.eval (Complex.ofRealHom ∘ a) (MvPolynomial.map Complex.ofRealHom q)).im = _
      rw [← he]
      rfl
    · intro z hz
      rw [MvPolynomial.eval_map]
      exact h z hz

theorem solution : Audit.A2678.claim_23 ↔ Audit.A2678s23.claim_1 := by
  constructor
  · intro h d p A B C hp hd ha hb hc hr
    obtain ⟨q, rfl⟩ := recoverReal hp
    rw [degComplex] at hd
    have rep : pencilRep q A B C := by
      refine ⟨(psdRe A).mpr ha, (psdRe B).mpr hb, hc, ?_⟩
      rcases hr with hr | hr
      · refine ⟨1, Or.inl rfl, fun z => ?_⟩
        rw [one_mul, ← MvPolynomial.eval_map]
        exact hr z
      · refine ⟨-1, Or.inr rfl, fun z => ?_⟩
        rw [neg_one_mul, ← MvPolynomial.eval_map]
        exact hr z
    have pd := h q d ((stableReal q).mp hp) hd A B C rep
    refine ⟨fun x y hx hy => (pdRe _).mp (pd x y hx hy),
      fun x y hx hy hn => (hn ((pdRe _).mp (pd x y hx hy))).elim, ?_⟩
    rintro ⟨v, hv, hav, hbv⟩
    have pos := (Matrix.posDef_iff_dotProduct_mulVec.mp (pd 1 1 one_pos one_pos)).2 hv
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      hav, hbv, smul_zero, add_zero, dotProduct_zero] at pos
    exact (lt_irrefl _ pos).elim
  · intro h q d hq hd A B C rep s t hs ht
    obtain ⟨ha, hb, hc, u, hu, hr⟩ := rep
    apply (pdRe _).mpr
    refine (h d (MvPolynomial.map Complex.ofRealHom q) A B C ((stableReal q).mpr hq)
      ((degComplex q).trans hd) ((psdRe A).mp ha) ((psdRe B).mp hb) hc ?_).1 s t hs ht
    rcases hu with rfl | rfl
    · left
      intro z
      rw [MvPolynomial.eval_map, hr z, one_mul]
    · right
      intro z
      rw [MvPolynomial.eval_map, hr z, neg_one_mul]

end Sub.S10020
