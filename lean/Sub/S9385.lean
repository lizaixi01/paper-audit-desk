import Audit.A3808

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9385

open Audit.A3808 Matrix
variable {n : ℕ}

lemma flip44 (L : GrMatrix n) (h : L.transpose = L) (x y : Fin n → ℝ) :
    x ⬝ᵥ (L *ᵥ y) = y ⬝ᵥ (L *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

lemma resid44 (G : GrGraph n) (P : GrMatrix n) (hp : grMoorePenrose (grLaplacian G) P)
    (x : Fin n → ℝ) :
    grLaplacian G *ᵥ (x - grLaplacian G *ᵥ (P *ᵥ x)) = 0 := by
  have h : (grLaplacian G).transpose = grLaplacian G := by
    ext i j
    simp [grLaplacianEntry,G.symmetric,eq_comm]
    split <;> simp_all
  have e := congrArg Matrix.transpose hp.1
  rw [transpose_mul,h,hp.2.2.1] at e
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, e, sub_self]

lemma cross44 (G H : GrGraph n) (P Q : GrMatrix n) (hc : grGraphConnected H)
    (hp : grMoorePenrose (grLaplacian G) P) (hq : grMoorePenrose (grLaplacian H) Q)
    (x : Fin n → ℝ) :
    (P *ᵥ x) ⬝ᵥ (grLaplacian H *ᵥ (Q *ᵥ x)) = grQuadratic P x := by
  let z := x - grLaplacian H *ᵥ (Q *ᵥ x)
  have hz : grQuadratic (grLaplacian H) z = 0 := by
    rw [grCfQuadraticAsDot,show grLaplacian H *ᵥ z = 0 from resid44 H Q hq x,dotProduct_zero]
  have eq := (grProvePrintedZeroEnergy n H hc z).mp hz
  have hn : grLaplacian G *ᵥ z = 0 := by
    ext i
    simp only [mulVec,dotProduct,grLaplacianEntry,sub_mul,Finset.sum_sub_distrib,ite_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Pi.zero_apply]
    rw [Finset.sum_mul]
    apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl (fun j _ => by rw [eq i j])
  have h := flip44 (P * grLaplacian G) hp.2.2.2 z (P *ᵥ x)
  rw [mulVec_mulVec,hp.2.1,← mulVec_mulVec,hn,mulVec_zero,dotProduct_zero] at h
  unfold z at h
  rw [sub_dotProduct,sub_eq_zero] at h
  rw [grCfQuadraticAsDot,dotProduct_comm,h]

lemma bound44 (G H : GrGraph n) (P Q : GrMatrix n) (hg : grGraphConnected G)
    (hh : grGraphConnected H) (hp : grMoorePenrose (grLaplacian G) P)
    (hq : grMoorePenrose (grLaplacian H) Q)
    (c : ℝ) (hc : 0 < c) (cmp : ∀ y, grQuadratic (grLaplacian H) y ≤ c * grQuadratic (grLaplacian G) y)
    (x : Fin n → ℝ) : grQuadratic P x ≤ c * grQuadratic Q x := by
  have h := (grProvePrintedNonnegativeEnergy n H (c • (Q *ᵥ x) - P *ᵥ x)).2
  have t : (grLaplacian H).transpose = grLaplacian H := by
    ext i j
    simp [grLaplacianEntry,H.symmetric,eq_comm]
    split <;> simp_all
  rw [grCfQuadraticAsDot,mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,flip44 _ t (Q *ᵥ x) (P *ᵥ x),cross44 H H Q Q hh hq hq,
    cross44 G H P Q hh hp hq,← grCfQuadraticAsDot] at h
  have k := cmp (P *ᵥ x)
  rw [grCfQuadraticAsDot (grLaplacian G),cross44 G G P P hg hp hp] at k
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem solution : Audit.A3808.claim_18 := by
  intro n G H P Q ε hg hh he he1 hp hq cmp x
  constructor
  · rw [one_div,inv_mul_le_iff₀ (by linarith : 0 < 1+ε)]
    exact bound44 G H P Q hg hh hp hq _ (by linarith) (fun y => (cmp y).2) x
  · apply bound44 H G Q P hh hg hq hp _ (by exact one_div_pos.mpr (by linarith))
    intro y
    rw [one_div,le_inv_mul_iff₀ (by linarith : 0 < 1-ε)]
    exact (cmp y).1

end Sub.S9385
