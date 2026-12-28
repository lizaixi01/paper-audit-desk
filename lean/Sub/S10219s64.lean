import Mathlib
import Audit.A10219
import Audit.A10219s64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s64

open Audit.A10219 Audit.A10219s64 Matrix
open scoped Matrix.Norms.L2Operator

private theorem vec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecNorm (fun i => x i) = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs,vecNorm]

private theorem op {d : ℕ} (X : RMat d d) : specNorm X = ‖X‖ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin X).toContinuousLinearMap
  let R := {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 ∧ r = ‖L x‖}
  have form : specNorm X = sSup R := by
    apply congrArg sSup
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      exact ⟨y,(vec y).symm.trans_le hx, vec (L y)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨fun i => x i,(vec x).trans_le hx,(vec (L x)).symm⟩
  rw [form]
  change sSup R = ‖L‖
  have zero : (0:ℝ) ∈ R := ⟨0,by simp,by simp⟩
  have ub : ∀ y ∈ R, y ≤ ‖L‖ := by
    rintro y ⟨x,hx,rfl⟩
    exact L.unit_le_opNorm x hx
  have bdd : BddAbove R := ⟨‖L‖,fun y hy => ub y hy⟩
  refine le_antisymm (csSup_le ⟨0,zero⟩ ub) ?_
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_csSup bdd zero)
  exact fun x hx => le_csSup bdd ⟨x,hx.le,rfl⟩

private theorem maximum {d k : ℕ} (y : Fin k → Fin d → ℝ) :
    maxVecNorm y = maxVec y := by
  apply congrArg sSup
  ext r
  exact exists_congr (fun _ => eq_comm)

private theorem allowed {k : ℕ} (p : ℝ) (hp : 0 < p) (h1 : p ≤ 1) (b : Fin k → Bool) :
    0 < (∏ i, if b i then p else 1-p) ↔ (p = 1 → ∀ i, b i = true) := by
  constructor
  · intro h e i
    by_contra hi
    have z : (∏ j, if b j then p else 1-p) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,e])
    exact h.ne' z
  · intro h
    apply Finset.prod_pos
    intro i _
    by_cases hi : b i = true
    · simpa [hi] using hp
    · have hlt : p < 1 := lt_of_le_of_ne h1 (fun he => hi (h he i))
      simpa [hi] using sub_pos.mpr hlt

private theorem sumNorm {d k : ℕ} (y : Fin k → Fin d → ℝ) (p : ℝ) (b : Fin k → Bool) :
    specNorm (centeredSum y p b) =
      ‖∑ i, ((if b i then 1 else 0 : ℝ)-p) • Audit.A10219.outer (y i) (y i)‖ := by
  rw [← op]
  apply congrArg specNorm
  funext a c
  simp [centeredSum,boolToReal,outerMatrix,Audit.A10219.outer,Matrix.sum_apply]

theorem solution : Audit.A10219.claim_64 ↔ Audit.A10219s64.claim_1 := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro d k hd hk p hp h1 y hy b hb
    rw [maximum] at hy
    rw [one_div, sumNorm, maximum]
    exact h d k y p hd hk hp h1 hy b ((allowed p hp h1 b).mpr hb)
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro d k y p hd hk hp h1
    dsimp only
    intro hy b hb
    rw [← maximum] at hy
    rw [← one_div, ← sumNorm, ← maximum]
    exact h d k hd hk p hp h1 y hy b ((allowed p hp h1 b).mp hb)

end Sub.S10219s64
