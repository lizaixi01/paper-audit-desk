import Mathlib
import Audit.A3649
import Audit.A3649s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3649s38

open Finset Matrix SimpleGraph

private theorem pages_agree (joined : Bool) (t : ℕ) :
    Audit.A3649s38.joinedPages joined t = Audit.A3649.pairPattern joined t := by
  ext u v
  cases u <;> cases v <;> exact Iff.rfl

private theorem pages_contained {V : Type} (G : SimpleGraph V) (joined : Bool) (t : ℕ) :
    (Audit.A3649s38.joinedPages joined t).IsContained G ↔ Audit.A3649.containsPattern G joined t := by
  rw [pages_agree]
  unfold Audit.A3649.containsPattern
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toHom,f.injective,fun _ _ h => f.toHom.map_adj h⟩
  · rintro ⟨f,hi,h⟩
    exact ⟨⟨⟨f,fun {x y} => h x y⟩,hi⟩⟩

private theorem edge_count_agrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    Audit.A3649s38.crossEdges G A B = Audit.A3649.between G A B := by
  unfold Audit.A3649s38.crossEdges Audit.A3649.between
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [SimpleGraph.adjMatrix_apply]

private theorem outside_agrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Audit.A3649s38.outside G u = Audit.A3649.others G u := by
  unfold Audit.A3649s38.outside Audit.A3649.others
  ext v
  rw [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_erase,
    and_iff_right (mem_univ v),and_iff_left (mem_univ v),not_or]


set_option maxHeartbeats 100000 in
theorem solution : Audit.A3649.claim_38 ↔ Audit.A3649s38.claim_1 := by
  unfold Audit.A3649.claim_38 Audit.A3649s38.claim_1
  dsimp only
  constructor
  · intro first V _ _ _ G _ k l hk hp hq u
    rw [pages_contained] at hp hq
    have hv : Audit.A3649.avoids G k l := ⟨hp,hq⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := first V G k l hk hv u
    rw [outside_agrees, edge_count_agrees]
    exact ⟨h₁.trans_eq h₂,h₂,h₃.symm,h₃.trans_le h₄⟩
  · intro second V _ _ _ G _ k l hk ⟨hp,hq⟩ u
    have hbook := mt (pages_contained G true (k + 1)).mp hp
    have hcomplete := mt (pages_contained G false (l + 1)).mp hq
    have h := second V G k l hk hbook hcomplete u
    rw [outside_agrees, edge_count_agrees] at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    exact ⟨h₁.trans_eq h₂.symm,h₂,h₃.symm,h₃.trans_le h₄⟩

end Sub.S3649s38
