import Audit.A10905
import Audit.A10905s10
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11095

open Audit.A10905 Audit.A10905s10
open scoped BigOperators Topology
variable {d : ℕ}
private abbrev V (d : ℕ) := Fin d → ℝ
private noncomputable def liftV (x : V d) : OptVec d := WithLp.toLp 2 x

private theorem unitV (x : V d) : ‖liftV x‖ = 1 ↔ onSphere x := by
  simp [EuclideanSpace.norm_eq,Real.sqrt_eq_one,onSphere,liftV]

private theorem sepV (x y : V d) : ‖liftV x - liftV y‖ = sep x y := by
  simp [EuclideanSpace.norm_eq,sep,liftV]

private theorem chiV (x : V d) : ‖sphereSlope (liftV x)‖ = chiSize x := by
  rw [EuclideanSpace.norm_eq]
  unfold chiSize
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  simp [sphereSlope,liftV,fourth,mul_assoc]

private theorem minV (x : V d) : sphereMinimum (liftV x) ↔ constrainedMin x := by
  unfold sphereMinimum constrainedMin IsLocalMinOn IsMinFilter
  rw [unitV,eventually_nhdsWithin_iff,Metric.eventually_nhds_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  constructor
  · intro h y hy hxy
    have he : dist (liftV y) (liftV x) < r := by
      rw [dist_comm,dist_eq_norm,sepV]
      exact hxy
    exact h he ((unitV y).mpr hy)
  · intro h y hy hmem
    have he : y = liftV y.ofLp := rfl
    rw [dist_comm,dist_eq_norm,he,sepV] at hy
    change ‖liftV y.ofLp‖ = 1 at hmem
    exact h y.ofLp ((unitV _).mp hmem) hy

private theorem axisV (x : V d) :
    (∃ i : Fin d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j, liftV x j = if j = i then s else 0) ↔ component x := by
  constructor
  · rintro ⟨i,s,hs,h⟩
    change ∀ j, x j = if j = i then s else 0 at h
    have he : x i = s := by simpa using h i
    exact ⟨i,he.symm ▸ hs,fun j hj => by simpa [hj] using h j⟩
  · rintro ⟨i,hi,h⟩
    refine ⟨i,x i,hi,?_⟩
    intro j
    split
    · subst j; rfl
    · exact h _ ‹_›

private theorem allV (p : OptVec d → Prop) :
    (∀ x, p x) ↔ ∀ x : V d, p (liftV x) :=
  ⟨fun h x => h (liftV x),fun h x => h x.ofLp⟩

private theorem someV (p : OptVec d → Prop) :
    (∃ x, p x) ↔ ∃ x : V d, p (liftV x) :=
  ⟨fun ⟨x,h⟩ => ⟨x.ofLp,h⟩,fun ⟨x,h⟩ => ⟨liftV x,h⟩⟩

theorem solution : Audit.A10905.claim_10 ↔ Audit.A10905s10.claim_1 := by
  unfold Audit.A10905.claim_10 Audit.A10905s10.claim_1
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  apply and_congr
  · rw [allV]
    apply forall_congr'
    intro x
    rw [minV,axisV]
  · dsimp only [saddle]
    rw [allV]
    apply forall_congr'
    intro x
    rw [unitV,chiV]
    apply forall_congr'
    intro _
    apply or_congr Iff.rfl
    apply or_congr
    · rw [someV]
      apply exists_congr
      intro v
      rw [unitV,neg_div]
      unfold unitDir
      exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
    · unfold nearMinimum
      rw [someV]
      apply exists_congr
      intro z
      rw [minV,sepV]
      apply and_congr Iff.rfl
      apply and_congr Iff.rfl
      rw [allV]
      apply forall_congr'
      intro y
      rw [unitV,sepV]
      apply forall_congr'
      intro _
      apply forall_congr'
      intro _
      rw [allV]
      apply forall_congr'
      intro v
      rw [unitV]
      exact ⟨fun h h' => h h'.2 h'.1,fun h ht hn => h ⟨hn,ht⟩⟩

end Sub.S11095
