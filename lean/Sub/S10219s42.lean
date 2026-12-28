import Mathlib
import Audit.A10219
import Audit.A10219s42

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s42

open Audit.A10219 Audit.A10219s42 Matrix

private def mat {n r : ℕ} (u : Fin r → Fin n → ℝ) : RMat n r := Matrix.of fun i k => u k i

private theorem ortho {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    OrthonormalFamily u ↔ frame (mat u) := by
  unfold OrthonormalFamily euclideanInner frame mat
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]

private theorem dimBound {n r : ℕ} (U : RMat n r) (h : frame U) : r ≤ n := by
  have hr := (Matrix.rank_mul_le_left Uᵀ U).trans (Matrix.rank_le_width Uᵀ)
  unfold frame at h
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hr

private theorem comp {n r : ℕ} (u : Fin r → Fin n → ℝ) (j : Fin r) (i : Fin n) :
    component u j i = u j i := by
  simp [component, euclideanInner, canonicalVector]

private theorem entry {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (u : Fin r → Fin n → ℝ) (b : ℝ) :
    maxEntrySq u ≤ b ↔ ∀ i k, (mat u i k)^2 ≤ b := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  unfold maxEntrySq
  simp only [comp,sq_abs,mat,Matrix.of_apply,ciSup_le_iff (Set.finite_range _).bddAbove]
  exact forall_comm

private theorem coh {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (u : Fin r → Fin n → ℝ) (μ : ℝ) :
    Audit.A10219s42.coherence u ≤ μ ↔ ∀ i, rowE (mat u) i ≤ μ * r / n := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < (r : ℝ) := by exact_mod_cast hr
  unfold Audit.A10219s42.coherence
  rw [div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm (n : ℝ),← le_div_iff₀ hp]
  rw [ciSup_le_iff (Set.finite_range _).bddAbove]
  simp only [projectionNormSq,comp,rowE,mat,Matrix.of_apply]

private theorem sameFamily (h : Audit.A10219.claim_42) {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (b : ℝ) (hb : 0 < b) (u : Fin r → Fin n → ℝ)
    (hu : OrthonormalFamily u) (bu : maxEntrySq u ≤ b / n) : Audit.A10219s42.coherence u ≤ b := by
  have fu := (ortho u).mp hu
  have bu' : boundedEntries (mat u) b := (entry hn hr u _).mp bu
  exact (coh hn hr u b).mpr
    (h n r (mat u) (mat u) b hr (dimBound _ fu) fu fu hb bu' bu').1

theorem solution : Audit.A10219.claim_42 ↔ Audit.A10219s42.claim_1 := by
  constructor
  · intro h n m r b u v hn hm hr hb hu hv h1 h2
    refine ⟨sameFamily h hn hr b hb u hu (h1.trans ?_),sameFamily h hm hr b hb v hv (h2.trans ?_)⟩
    · exact div_le_div_of_nonneg_left hb.le (by positivity) (le_max_left _ _)
    · exact div_le_div_of_nonneg_left hb.le (by positivity) (le_max_right _ _)
  · intro h n r U V b hr hnr hu hv hb bu bv
    let u := fun k i => U i k
    let v := fun k j => V j k
    have hn := hr.trans_le hnr
    have e := h n n r b u v hn hn hr hb ((ortho u).mpr hu) ((ortho v).mpr hv)
    rw [max_self] at e
    obtain ⟨eu,ev⟩ := e ((entry hn hr u _).mpr bu) ((entry hn hr v _).mpr bv)
    exact ⟨(coh hn hr u b).mp eu,(coh hn hr v b).mp ev⟩

end Sub.S10219s42
