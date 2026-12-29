import Mathlib
import Audit.A10236
import Audit.A10236s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s32

open Audit.A10236 Audit.A10236s32 Matrix Filter
open scoped Topology

variable {n p : ℕ}

private theorem spectral32 (A : Design p p) (ha : A.IsHermitian) :
    ∃ B, IsMoorePenrose A B := by
  let F := Unitary.conjStarAlgAut ℝ (Design p p) ha.eigenvectorUnitary
  let a : Fin p → ℝ := RCLike.ofReal ∘ ha.eigenvalues
  let b (i : Fin p) := (a i)⁻¹
  have key : A = F (diagonal a) := ha.spectral_theorem
  have sy (x : Fin p → ℝ) : (F (diagonal x))ᵀ = F (diagonal x) := by
    have st (D : Design p p) : Dᵀ = star D := by
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [st,← map_star]
    congr 1
    rw [← st]
    ext i j
    by_cases e : i = j
    · subst j; rfl
    · simp [Matrix.diagonal,e,Ne.symm e]
  refine ⟨F (diagonal b),?_⟩
  rw [key]
  unfold IsMoorePenrose
  simp only [← map_mul,diagonal_mul_diagonal]
  refine ⟨?_,?_,sy _,sy _⟩
  · have v : (fun i => a i * b i * a i) = a := by
      funext i
      by_cases z : a i = 0
      · simp [b,z]
      · simp [b,z]
    rw [v]
  · have v : (fun i => b i * a i * b i) = b := by
      funext i
      by_cases z : a i = 0
      · simp [b,z]
      · simp [b,z]
    rw [v]

private theorem agree32 {A B C : Design p p} (hb : IsMoorePenrose A B) (hc : IsMoorePenrose A C) :
    B = C := by
  have u : A*B = A*C := by
    calc
      A*B = (A*C)*(A*B) := by rw [← mul_assoc,hc.1]
      _ = ((A*B)*(A*C))ᵀ := by rw [transpose_mul,hb.2.2.1,hc.2.2.1]
      _ = A*C := by rw [← mul_assoc,hb.1,hc.2.2.1]
  have v : B*A = C*A := by
    calc
      B*A = (B*A)*(C*A) := by rw [mul_assoc,← mul_assoc A,hc.1]
      _ = ((C*A)*(B*A))ᵀ := by rw [transpose_mul,hb.2.2.2,hc.2.2.2]
      _ = C*A := by rw [mul_assoc,← mul_assoc A,hb.1,hc.2.2.2]
  calc
    B = B * (A*B) := by rw [← mul_assoc,hb.2.1]
    _ = C := by rw [u,← mul_assoc,v,hc.2.1]

private theorem gram32 (X : Design n p) : IsMoorePenrose (Xᵀ * X) (mpInverse (Xᵀ * X)) := by
  have g : (Xᵀ * X).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self X
  have e := spectral32 _ g
  rw [mpInverse,dif_pos e]
  exact e.choose_spec

theorem solution : Audit.A10236.claim_32 ↔ Audit.A10236s32.claim_1 := by
  constructor
  · intro h n p _ hp X y
    exact h n p hp X y _ (gram32 X)
  · intro h n p hp X y B hb
    by_cases hn : 0 < n
    · rw [agree32 (show IsMoorePenrose (Xᵀ * X) B from hb) (gram32 X)]
      exact h n p hn hp X y
    · obtain rfl : n = 0 := by omega
      have hy : y = 0 := Subsingleton.elim _ _
      rw [hy]
      unfold ridge
      simp only [Matrix.mulVec_zero]
      exact tendsto_const_nhds (x := (0:Col p))

end Sub.S10236s32
