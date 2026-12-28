import Mathlib
import Audit.A10219
import Audit.A10219s69

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s69

open Audit.A10219 Audit.A10219s69 Matrix

private def mat {n r : ℕ} (u : Fin r → Fin n → ℝ) : RMat n r := Matrix.of fun i k => u k i

private theorem ortho {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    claim1Orthonormal u ↔ frame (mat u) := by
  unfold claim1Orthonormal frame mat
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]

private theorem colNorm {n r : ℕ} (U : RMat n r) (h : frame U) (i : Fin n) :
    ∑ j, (proj U j i)^2 = rowE U i := by
  have hP : (proj U)ᵀ * proj U = proj U := by
    unfold proj
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U]
    unfold frame at h
    rw [h,Matrix.one_mul]
  have hj : ((proj U)ᵀ * proj U) i i = proj U i i := congrArg (fun M => M i i) hP
  rw [Matrix.mul_apply] at hj
  simp only [Matrix.transpose_apply] at hj
  have hd : proj U i i = rowE U i := by
    simp only [proj,Matrix.mul_apply,Matrix.transpose_apply,rowE,sq]
  simpa only [sq] using hj.trans hd

private theorem coherence {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (u : Fin r → Fin n → ℝ) (hu : frame (mat u)) (μ : ℝ) :
    claim1Coherence n r (claim1Gram u) ≤ μ ↔
    ∀ i, rowE (mat u) i ≤ μ * r / n := by
  have hG : claim1Gram u = proj (mat u) := rfl
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < (r : ℝ) := by exact_mod_cast hr
  unfold claim1Coherence
  rw [hG]
  simp only [colNorm (mat u) hu]
  let f := rowE (mat u)
  have hf : (Set.range f).Finite := Set.finite_range f
  have ne : (Set.range f).Nonempty := ⟨f ⟨0,hn⟩,⟨0,hn⟩,rfl⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm (n : ℝ),← le_div_iff₀ hp]
  constructor
  · intro h i
    exact (le_csSup hf.bddAbove (Set.mem_range_self i)).trans h
  · intro h
    apply csSup_le ne
    rintro _ ⟨i,rfl⟩
    exact h i

private theorem coeff {m n : ℕ} (X : RMat m n) (i : Fin m) (j : Fin n) :
    claim1MatInner X (claim1Elem i j) = X i j := by
  simp [claim1MatInner,claim1Elem,ite_and]

private theorem sqEnergy {m n : ℕ} (X : RMat m n) :
    ∑ i, ∑ j, |X i j|^2 = energy X := by
  simp only [sq_abs]
  simp only [energy,pairing,sq]

private theorem measures {m n r : ℕ} (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (i : Fin m) (j : Fin n) (c : ℝ) :
    let X := tangentProj (mat u) (mat v)
    let Z := ∑ a, ∑ b, |X (unitEntry a b) i j| ^ 2
    let T := claim1ProjT (claim1Gram u) (claim1Gram v)
    let z := ∑ a, ∑ b, |claim1MatInner (T (claim1Elem a b)) (claim1Elem i j)| ^ 2
    let w := ∑ a, ∑ b, |claim1MatInner (T (claim1Elem i j)) (claim1Elem a b)| ^ 2
    (Z = energy (X (unitEntry i j)) ∧ Z ≤ c) ↔
    (z = w ∧ w = claim1FrobSq (T (claim1Elem i j)) ∧ claim1FrobSq (T (claim1Elem i j)) ≤ c) := by
  dsimp only
  simp only [coeff, sqEnergy]
  constructor
  · rintro ⟨he,hb⟩
    exact ⟨he,rfl,he.ge.trans hb⟩
  · rintro ⟨he,_,hb⟩
    exact ⟨he,he.le.trans hb⟩

theorem solution : Audit.A10219.claim_69 ↔ Audit.A10219s69.claim_1 := by
  constructor
  · intro h m n r hm hn hr hmr hnr u v huo hvo
    dsimp only
    intro μ hμ hbu hbv i j
    have hu := (ortho u).mp huo
    have hv := (ortho v).mp hvo
    apply (measures u v i j (2 * μ * r / ((min m n : ℕ) : ℝ))).mp
    exact h m n r (mat u) (mat v) μ hr hmr hnr hu hv hμ
      ⟨(coherence hm hr u hu μ).mp hbu, (coherence hn hr v hv μ).mp hbv⟩ i j
  · intro h m n r U V μ hr hmr hnr hu hv hμ h0 i j
    let u := fun k i => U i k
    let v := fun k j => V j k
    have hm := hr.trans_le hmr
    have hn := hr.trans_le hnr
    exact (measures u v i j (2 * μ * r / ((min m n : ℕ) : ℝ))).mpr
      (h m n r hm hn hr hmr hnr u v ((ortho u).mpr hu) ((ortho v).mpr hv)
        μ hμ ((coherence hm hr u hu μ).mpr h0.1) ((coherence hn hr v hv μ).mpr h0.2) i j)

end Sub.S10219s69
