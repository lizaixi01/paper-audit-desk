import Mathlib
import Audit.A3837
import Audit.A3837s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3837s50

open Finset

private theorem partition_agrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) :
    (Audit.A3837.bigraph G A B ∧ A ∪ B = univ) ↔ Audit.A3837s50.colorParts G A B := by
  unfold Audit.A3837.bigraph Audit.A3837.stableIn Audit.A3837s50.colorParts
  constructor
  · intro ⟨⟨hdisj,hA,hB⟩,hunion⟩
    have cover (z : V) : z ∈ A ∨ z ∈ B := by
      apply mem_union.mp
      rw [hunion]
      exact mem_univ z
    refine ⟨cover,fun z hz => disjoint_left.mp hdisj hz,?_⟩
    intro x y he
    rcases cover x with hx | hx
    · rcases cover y with hy | hy
      · exact absurd he (hA x hx y hy)
      · exact Or.inl ⟨hx,hy⟩
    · rcases cover y with hy | hy
      · exact Or.inr ⟨hx,hy⟩
      · exact absurd he (hB x hx y hy)
  · intro ⟨cover,hdisj,hcross⟩
    refine ⟨⟨disjoint_left.mpr (fun z hz => hdisj z hz),?_,?_⟩,?_⟩
    · intro x hx y hy he
      rcases hcross x y he with hh | hh
      · exact hdisj y hy hh.2
      · exact hdisj x hx hh.1
    · intro x hx y hy he
      rcases hcross x y he with hh | hh
      · exact hdisj x hh.1 hx
      · exact hdisj y hh.2 hy
    · ext z
      exact ⟨fun _ => mem_univ z, fun _ => mem_union.mpr (cover z)⟩

private theorem degrees_agree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    Audit.A3837s50.valence G v = Audit.A3837.deg G univ v := by
  classical
  have hn : G.neighborSet v = (Audit.A3837.nb G univ v : Set V) := by
    ext u
    change G.Adj v u ↔ u ∈ Audit.A3837.nb G univ v
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ u,h⟩, fun h => (mem_filter.mp h).2⟩
  rw [Audit.A3837s50.valence,hn,Set.ncard_coe_finset,Audit.A3837.deg]

private theorem layer_agrees {V : Type} [Fintype V] (G : SimpleGraph V) (w z : V) (k : ℕ) :
    z ∈ Audit.A3837.shellG G w k ↔ z ∈ Audit.A3837s50.distanceLayer G w k := by
  unfold Audit.A3837.shellG Audit.A3837s50.distanceLayer
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ z,h⟩⟩

private theorem neighbors_agree {V : Type} [Fintype V] (G : SimpleGraph V) (w z : V) (k : ℕ) :
    Audit.A3837.nb G univ z ⊆ Audit.A3837.shellG G w k ↔
      G.neighborSet z ⊆ Audit.A3837s50.distanceLayer G w k := by
  classical
  constructor
  · intro h u hu
    exact (layer_agrees G w u k).mp (h (mem_filter.mpr ⟨mem_univ u,hu⟩))
  · intro h u hu
    exact (layer_agrees G w u k).mpr (h (mem_filter.mp hu).2)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3837.claim_50 ↔ Audit.A3837s50.claim_1 := by
  unfold Audit.A3837.claim_50 Audit.A3837s50.claim_1
  constructor
  · intro first V _ _ G A B w hcolor hw hconn hmax k z
    obtain ⟨hparts,huniv⟩ := (partition_agrees G A B).mpr hcolor
    have hm : Audit.A3837.maximumAt G univ w := by
      refine ⟨mem_univ w,?_⟩
      intro v _
      rw [← degrees_agree,← degrees_agree]
      exact hmax v
    have h := first V G A B w hconn hparts huniv hw hm k
    rw [← layer_agrees,h,mem_filter]
    exact ⟨fun hz => (neighbors_agree G w z k).mp hz.2,
      fun hz => ⟨mem_univ z,(neighbors_agree G w z k).mpr hz⟩⟩
  · intro second V _ _ G A B w hconn hparts huniv hw hmax k
    have hm (v : V) : Audit.A3837s50.valence G v ≤ Audit.A3837s50.valence G w := by
      rw [degrees_agree,degrees_agree]
      exact hmax.2 v (mem_univ v)
    have h := second V G A B w ((partition_agrees G A B).mp ⟨hparts,huniv⟩) hw hconn hm k
    ext z
    rw [layer_agrees,h z,mem_filter]
    exact ⟨fun hz => ⟨mem_univ z,(neighbors_agree G w z k).mpr hz⟩,
      fun hz => (neighbors_agree G w z k).mp hz.2⟩

end Sub.S3837s50
