import Mathlib
import Audit.A3770
import Audit.A3770s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s20

open Finset Matrix SimpleGraph

set_option maxHeartbeats 100000 in
private theorem greatest_agrees {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    Audit.A3770.mu G = x ↔ IsGreatest (Set.range (G.isHermitian_adjMatrix ℝ).eigenvalues) x := by
  let E := (G.isHermitian_adjMatrix ℝ).eigenvalues
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty) E
    refine ⟨⟨i,hi.symm.trans hx⟩,?_⟩
    rintro y ⟨j,rfl⟩
    exact (Finset.le_sup' E (Finset.mem_univ j)).trans_eq hx
  · rintro ⟨⟨i,hi⟩,h⟩
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty E fun j _ => h ⟨j,rfl⟩)
      (hi ▸ Finset.le_sup' E (Finset.mem_univ i))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3770.claim_20 ↔ Audit.A3770s20.claim_1 := by
  unfold Audit.A3770.claim_20 Audit.A3770s20.claim_1 Audit.A3770.profile
  dsimp only
  constructor
  · intro first V _ _ _ G _ hn h₁ h₂
    obtain ⟨⟨k,hk,he⟩,hd,hm,hμ⟩ := first V G hn ⟨h₁,h₂⟩
    exact ⟨⟨k,hk,he,hd⟩,hm,(greatest_agrees G _).mp hμ⟩
  · intro second V _ _ _ G _ hn ⟨h₁,h₂⟩
    obtain ⟨⟨k,hk,he,hd⟩,hm,hμ⟩ := second V G hn h₁ h₂
    exact ⟨⟨k,hk,he⟩,hd,hm,(greatest_agrees G _).mpr hμ⟩

end Sub.S3770s20
