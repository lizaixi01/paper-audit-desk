import Mathlib
import Audit.A10219
import Audit.A10219s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s40

open Audit.A10219 Audit.A10219s40 Matrix

private def mat {n r : ℕ} (u : Fin r → Fin n → ℝ) : RMat n r := Matrix.of fun i k => u k i

private theorem ortho {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    orthonormalFamily u ↔ frame (mat u) := by
  unfold orthonormalFamily frame mat
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]

private theorem dimBound {n r : ℕ} (U : RMat n r) (h : frame U) : r ≤ n := by
  have hr := (Matrix.rank_mul_le_left Uᵀ U).trans (Matrix.rank_le_width Uᵀ)
  unfold frame at h
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hr

private theorem coh {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (u : Fin r → Fin n → ℝ) (μ : ℝ) :
    Audit.A10219s40.coherence u ≤ μ ↔ ∀ i, rowE (mat u) i ≤ μ * r / n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < (r : ℝ) := by exact_mod_cast hr
  let f := rowE (mat u)
  have hf : (Set.range f).Finite := Set.finite_range f
  have ne : (Set.range f).Nonempty := ⟨f ⟨0,hn⟩,⟨0,hn⟩,rfl⟩
  have e : Audit.A10219s40.coherence u = ((n:ℝ) / r) * sSup (Set.range f) := by
    have hf' : f = fun i => ∑ k, u k i * u k i := by
      funext i
      simp only [f,rowE,mat,Matrix.of_apply,sq]
    rw [hf']
    rfl
  rw [e,div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm (n : ℝ),← le_div_iff₀ hp]
  constructor
  · intro h i
    exact (le_csSup hf.bddAbove (Set.mem_range_self i)).trans h
  · intro h
    apply csSup_le ne
    rintro _ ⟨i,rfl⟩
    exact h i

private theorem mx {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) (b : ℝ) :
    matrixMaxAbs u v ≤ b ↔ ∀ i j, |(mat u * (mat v)ᵀ) i j| ≤ b := by
  let f : Fin m × Fin n → ℝ := fun p => |pairEntry u v p.1 p.2|
  let p : Fin m × Fin n := (⟨0,hm⟩,⟨0,hn⟩)
  have ne : (Set.range f).Nonempty := ⟨f p,p,rfl⟩
  constructor
  · intro h i j
    exact (le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self (i,j))).trans h
  · intro h
    apply csSup_le ne
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact h i j

theorem solution : Audit.A10219.claim_40 ↔ Audit.A10219s40.claim_1 := by
  constructor
  · rintro h m n r μ σ u v M hm hn hr hu hv _ _ ⟨hμ,hc⟩
    have fu := (ortho u).mp hu
    have fv := (ortho v).mp hv
    have h0 : aZero (mat u) (mat v) μ :=
      ⟨(coh hm hr u μ).mp (max_le_iff.mp hc).1,(coh hn hr v μ).mp (max_le_iff.mp hc).2⟩
    refine ⟨by positivity, (mx hm hn u v _).mpr ?_⟩
    exact h m n r (mat u) (mat v) μ hr (dimBound _ fu) (dimBound _ fv) fu fv hμ h0
  · intro h m n r U V μ hr hmr hnr hu hv hμ h0
    let u := fun k i => U i k
    let v := fun k j => V j k
    let σ : Fin r → ℝ := fun _ => 1
    have hm := hr.trans_le hmr
    have hn := hr.trans_le hnr
    have ha : AssumptionA0 u v μ := ⟨hμ,max_le ((coh hm hr u μ).mpr h0.1)
      ((coh hn hr v μ).mpr h0.2)⟩
    have hh := h m n r μ σ u v (svdExpansion σ u v) hm hn hr
      ((ortho u).mpr hu) ((ortho v).mpr hv) (fun _ => zero_lt_one) rfl ha
    exact (mx hm hn u v _).mp hh.2

end Sub.S10219s40
