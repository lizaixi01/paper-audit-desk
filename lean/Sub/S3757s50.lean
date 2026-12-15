import Mathlib
import Audit.A3757
import Audit.A3757s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3757s50

theorem solution : Audit.A3757.claim_50 ↔ Audit.A3757s50.claim_1 := by
  constructor
  · intro h50 V G w k hB hC hk
    have hconn : (⊥ : SimpleGraph PUnit).Connected := by
      refine ⟨?_⟩
      intro a b
      cases a
      cases b
      exact ⟨SimpleGraph.Walk.nil⟩
    have hbig : Audit.A3757.bigraph (⊥ : SimpleGraph PUnit) {PUnit.unit} ∅ := by
      refine ⟨by simp, ?_, ?_⟩ <;> simp [Audit.A3757.stableIn]
    have hcover : ({PUnit.unit} ∪ ∅ : Finset PUnit) = Finset.univ := by
      ext x
      cases x
      simp
    have hw : PUnit.unit ∈ ({PUnit.unit} : Finset PUnit) := by simp
    have hmax : Audit.A3757.maximumAt (⊥ : SimpleGraph PUnit) Finset.univ PUnit.unit := by
      refine ⟨by simp, ?_⟩
      intro j hj
      simp [Audit.A3757.deg, Audit.A3757.nb]
    have hspec := h50 PUnit (⊥ : SimpleGraph PUnit) {PUnit.unit} ∅ PUnit.unit hconn hbig hcover hw hmax 1
    have hrhs : PUnit.unit ∈ Finset.univ.filter (fun i => Audit.A3757.nb (⊥ : SimpleGraph PUnit) Finset.univ i ⊆ Audit.A3757.shellG (⊥ : SimpleGraph PUnit) PUnit.unit 1) := by
      simp [Audit.A3757.nb]
    have hnot : PUnit.unit ∉ Audit.A3757.shellG (⊥ : SimpleGraph PUnit) PUnit.unit (1 + 1) := by
      simp [Audit.A3757.shellG]
    have hmem : PUnit.unit ∈ Audit.A3757.shellG (⊥ : SimpleGraph PUnit) PUnit.unit (1 + 1) := by
      rw [hspec]
      exact hrhs
    have hfalse : False := hnot hmem
    cases hfalse
  · intro h1 V _ _ G L R w _ _ _ _ _ n
    have hbip : Audit.A3757s50.PaperBipartite PUnit (⊥ : SimpleGraph PUnit) := by
      refine ⟨Set.univ, ∅, by simp, by simp, ?_⟩
      intro u v huv
      simp at huv
    have hconn : Audit.A3757s50.ConnectedFrom PUnit (⊥ : SimpleGraph PUnit) PUnit.unit := by
      intro v
      cases v
      exact ⟨0, rfl⟩
    have hspec := h1 PUnit (⊥ : SimpleGraph PUnit) PUnit.unit 2 hbip hconn (by omega)
    have hrhs : PUnit.unit ∈ {v : PUnit | (⊥ : SimpleGraph PUnit).neighborSet v ⊆ Audit.A3757s50.DistanceLayer PUnit (⊥ : SimpleGraph PUnit) PUnit.unit (2 - 1)} := by
      intro x hx
      simp [SimpleGraph.neighborSet] at hx
    have hmem1 : PUnit.unit ∈ Audit.A3757s50.ReachWithin PUnit (⊥ : SimpleGraph PUnit) 1 PUnit.unit := by
      simp [Audit.A3757s50.ReachWithin]
    have hnot : PUnit.unit ∉ Audit.A3757s50.DistanceLayer PUnit (⊥ : SimpleGraph PUnit) PUnit.unit 2 := by
      simp [Audit.A3757s50.DistanceLayer, hmem1]
    have hmem2 : PUnit.unit ∈ Audit.A3757s50.DistanceLayer PUnit (⊥ : SimpleGraph PUnit) PUnit.unit 2 := by
      rw [hspec]
      exact hrhs
    have hfalse : False := hnot hmem2
    cases hfalse

end Sub.S3757s50
