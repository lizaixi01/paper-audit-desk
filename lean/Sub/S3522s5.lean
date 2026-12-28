import Mathlib
import Audit.A3522
import Audit.A3522s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s5

open Audit.A3522 Audit.A3522s5
open scoped Classical

private theorem dot {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]

private theorem unit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x.ofLp ⬝ᵥ x.ofLp = 1 ↔ ‖x‖ = 1 := by
  rw [← dot,real_inner_self_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    rw [h,one_pow]


private theorem unitLine {d : ℕ} (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (h : Module.finrank ℝ U = 1) : ∃ x ∈ U, ‖x‖ = 1 := by
  letI : Nontrivial U := Module.nontrivial_of_finrank_pos (R:=ℝ) (by rw [h]; decide)
  obtain ⟨y,hy⟩ := exists_ne (0:U)
  let z := ‖y‖⁻¹ • y
  exact ⟨z.val,z.property, norm_smul_inv_norm (𝕜:=ℝ) (x:=y) hy⟩

private theorem family {d n : ℕ} {α : ℝ} (small : α < 1) :
    HasEquiangularLines d α n ↔ equiangularFamily α d n := by
  constructor
  · rintro ⟨v,hv,pair⟩
    let x : Fin n → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (v i)
    have norm (i) : ‖x i‖ = 1 := (unit (x i)).mp (hv i)
    have innerPair (i j) (ne : i ≠ j) : |inner ℝ (x i) (x j)| = α := by
      rw [dot]
      exact pair i j ne
    let f := fun i => Submodule.span ℝ {x i}
    have mag (i) (a : ℝ) (ha : ‖a • x i‖ = 1) : |a| = 1 := by
      rwa [norm_smul,norm i,mul_one,Real.norm_eq_abs] at ha
    refine ⟨f,fun i => finrank_span_singleton ?_,?_,?_⟩
    · exact norm_ne_zero_iff.mp ((norm i).trans_ne one_ne_zero)
    · intro i j link
      by_contra ne
      have hij : x i ∈ f j := link ▸ (show x i ∈ f i from Submodule.mem_span_singleton_self _)
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hij
      have one := mag j a (ha.symm ▸ norm i)
      have e := innerPair i j ne
      rw [← ha,real_inner_smul_left,real_inner_self_eq_norm_sq,norm,one_pow,mul_one,one] at e
      exact small.ne e.symm
    · intro i j ne y z hy hz yn zn
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
        mag i a yn,mag j b zn,innerPair i j ne,one_mul,one_mul]
  · rintro ⟨f,dim,_,pair⟩
    choose x hx norm using fun i => unitLine (f i) (dim i)
    refine ⟨fun i => (x i).ofLp,fun i => (unit _).mpr (norm i),?_⟩
    intro i j ne
    rw [← dot]
    exact pair i j ne _ _ (hx i) (hx j) (norm i) (norm j)

private theorem adj {n : ℕ} (G : SimpleGraph (Fin n)) : adjMat G = G.adjMatrix ℝ := by
  ext x y
  simp [adjMat,SimpleGraph.adjMatrix]

theorem solution : Audit.A3522.claim_5 ↔ Audit.A3522s5.claim_1 := by
  constructor
  · intro h α d n ha small
    rw [← family small]
    simp only [spectralMatrix,spectralLam,adj,allOnesMatrix]
    exact h α ha small d n
  · intro h α ha small d n
    have e := h α d n ha small
    rw [← family small] at e
    simp only [spectralMatrix,spectralLam,adj,allOnesMatrix] at e
    exact e

end Sub.S3522s5
