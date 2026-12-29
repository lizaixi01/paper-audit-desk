import Mathlib
import Audit.A3528
import Audit.A3528s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s5

open Audit.A3528 Audit.A3528s5 Matrix
open Classical
variable {n d : ℕ}

private abbrev liftM : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix

private theorem atEntry (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    liftM M i j = (M i j : ℂ) := rfl

private theorem faithful : Function.Injective (liftM (n := n)) := by
  intro M N h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun T : Matrix (Fin n) (Fin n) ℂ => T i j) h)

private theorem extendCoeff (x : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    liftM (x • M) = (x : ℂ) • liftM M := by
  ext i j
  simp [atEntry]

private theorem extendAdj (X : SimpleGraph (Fin n)) :
    liftM (adjacency X) = X.adjMatrix ℂ := by
  ext i j
  by_cases h : X.Adj i j <;> simp [atEntry, adjacency, SimpleGraph.adjMatrix_apply, h]

private theorem extendSum :
    liftM (Matrix.of (fun _ _ : Fin n => (1 : ℝ))) = Matrix.of (fun _ _ => (1 : ℂ)) := by
  ext i j
  simp [atEntry]

private theorem extendTranspose (M : Matrix (Fin n) (Fin n) ℝ) :
    liftM M.transpose = (liftM M).transpose := rfl

private theorem extendScheme (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) :
    associationScheme A ↔ IsAssociationScheme (fun k => liftM (A k)) := by
  constructor
  · rintro ⟨ho,hs,he,ha,p,hm⟩
    refine ⟨?_,by simp only [ho,map_one],fun k => ?_,?_,fun i j => ?_⟩
    · intro k i j
      rcases he k i j with h|h <;> simp [atEntry,h]
    · rw [← extendTranspose,hs]
    · rw [← map_sum,ha,extendSum]
    · refine ⟨p i j,?_⟩
      rw [← map_mul,hm,map_sum]
      simp only [extendCoeff,Complex.ofReal_intCast]
  · rintro ⟨he,ho,hs,ha,hp⟩
    choose p h using hp
    refine ⟨faithful ?_,fun i => faithful ?_,?_,faithful ?_,p,fun i j => faithful ?_⟩
    · rw [map_one]
      exact ho
    · rw [extendTranspose,hs]
    · intro k i j
      simpa only [atEntry,Complex.ofReal_eq_zero,Complex.ofReal_eq_one] using he k i j
    · rw [map_sum,ha,extendSum]
    · rw [map_mul,h,map_sum]
      simp only [extendCoeff,Complex.ofReal_intCast]

private theorem represent (X : SimpleGraph (Fin n))
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) :
    associationScheme A ∧ belongsToScheme X A ↔
    BelongsToScheme X (fun k => liftM (A k)) := by
  unfold BelongsToScheme belongsToScheme
  rw [extendScheme,Submodule.mem_span_range_iff_exists_fun ℝ]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun j => c j,?_⟩
    rw [← extendAdj,← hc,map_sum]
    simp only [extendCoeff]
  · rintro ⟨c,hc⟩
    refine ⟨fun j => (c j).re,?_⟩
    rw [← extendAdj] at hc
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i j).re) hc.symm
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, atEntry,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h

private theorem realForm {A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℂ}
    (h : IsAssociationScheme A) :
    ∃ B : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ, (fun k => liftM (B k)) = A := by
  refine ⟨fun k i j => (A k i j).re, ?_⟩
  funext k
  ext i j
  change ((A k i j).re : ℂ) = A k i j
  rcases h.1 k i j with u|u <;> simp [u]

private theorem walkInScheme (X : SimpleGraph (Fin n)) :
    perfectStateTransfer X ↔ ∃ t, HasPSTAt X t := by
  have hmap : (adjacency X).map (algebraMap ℝ ℂ) = X.adjMatrix ℂ := extendAdj X
  have hwalk : ∀ t, quantumWalk (X.adjMatrix ℂ) t = transitionMatrix X t := by
    intro t
    unfold quantumWalk transitionMatrix
    rw [NormedSpace.exp_eq_tsum ℂ]
    refine tsum_congr fun k => ?_
    rw [smul_pow,smul_smul,div_eq_mul_inv,mul_comm]
  unfold perfectStateTransfer
  simp only [hmap,hwalk,HasPSTAt]
  constructor
  · rintro ⟨u,v,ne,t,h⟩
    exact ⟨t,u,v,ne,h⟩
  · rintro ⟨t,u,v,ne,h⟩
    exact ⟨u,v,ne,t,h⟩

private theorem integralIff (X : SimpleGraph (Fin n)) :
    hasIntegerEigenvalues (adjacency X) ↔
      ∀ z : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (X.adjMatrix ℂ)) z →
        ∃ k : ℤ, z = (k : ℂ) := by
  have hmap : (adjacency X).map (algebraMap ℝ ℂ) = X.adjMatrix ℂ := extendAdj X
  simp only [hasIntegerEigenvalues, hmap, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_toLin']
  exact forall_congr' fun z => imp_congr_right fun _ => exists_congr fun k => eq_comm

theorem solution : Audit.A3528.claim_5 ↔ Audit.A3528s5.claim_1 := by
  constructor
  · intro h n d X A hs hb hp
    apply (integralIff X).mpr
    exact h n d X _ ((represent X A).mp ⟨hs,hb⟩) ((walkInScheme X).mp hp)
  · intro h n d X A ha hp
    obtain ⟨B,hB⟩ := realForm ha.1
    rw [← hB] at ha
    obtain ⟨hs,hb⟩ := (represent X B).mpr ha
    exact (integralIff X).mp (h n d X B hs hb ((walkInScheme X).mpr hp))

end Sub.S3528s5
