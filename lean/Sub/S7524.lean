import Mathlib
import Audit.A4765
import Audit.A4765s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7524

open Audit.A4765 Audit.A4765s26

def embed (i : Fin 3) : D3 := ⟨⟨i.val, by omega⟩⟩

theorem embed_inj : Function.Injective embed := by
  intro i j h
  have he := congrArg (fun x : D3 => x.id.val) h
  exact Fin.ext he

theorem below_equiv (i j : Fin 3) : embed i ≤ embed j ↔ i ≤ j := by
  change heThree.le (embed i).id (embed j).id = true ↔ i ≤ j
  revert i j
  decide +kernel

theorem map_commutes (i : Fin 3) : lowMap (embed i) = embed (f0 i) := by
  apply dot_inj
  revert i
  decide +kernel

theorem full_interval (x : D3) (hx : x ∈ Set.Icc (⟨0⟩ : D3) ⟨2⟩) :
    ∃ i, x = embed i := by
  have aux : ∀ j : Fin 10, heThree.le j 2 = true → ∃ i : Fin 3, j = (embed i).id := by
    decide +kernel
  obtain ⟨i,h⟩ := aux x.id hx.2
  exact ⟨i, dot_inj h⟩

theorem in_interval (i : Fin 3) : embed i ∈ Set.Icc (⟨0⟩ : D3) ⟨2⟩ := by
  exact ⟨(below_equiv 0 i).mpr (Fin.zero_le _),
    (below_equiv i 2).mpr (by omega)⟩

theorem sup_in_chain (S : Finset (Fin 3)) (hs : S.Nonempty) : S.sup id ∈ S := by
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup S hs id
  rw [e]
  exact hi

theorem map_join_chain (g : Fin 3 → Fin 3) (hg : Monotone g)
    (S : Finset (Fin 3)) (hs : S.Nonempty) : g (S.sup id) = S.sup g := by
  apply le_antisymm
  · exact Finset.le_sup (f := g) (sup_in_chain S hs)
  · exact Finset.sup_le (fun i hi => hg (Finset.le_sup (f := id) hi))

theorem solution : Audit.A4765.claim_26 ↔ Audit.A4765s26.claim_1 := by
  constructor
  · intro h
    have core (i : Fin 3) := h.1 _ (in_interval i)
    have mon : Monotone f0 := by
      change ∀ ⦃i j : Fin 3⦄, i ≤ j → f0 i ≤ f0 j
      decide +kernel
    refine ⟨?_, ?_, map_join_chain f0 mon, ?_, ?_⟩
    · intro i
      apply (below_equiv _ _).mp
      rw [← map_commutes]
      exact (core i).2.1
    · intro i
      apply embed_inj
      rw [← map_commutes, ← map_commutes]
      exact (core i).2.2
    · intro i hi j hj
      rcases le_total i j with l|l
      · rw [min_eq_left l, max_eq_right l]
        exact ⟨hi,hj⟩
      · rw [min_eq_right l, max_eq_left l]
        exact ⟨hj,hi⟩
    · intro x _ S sub hs
      exact ⟨sub (sup_in_chain S hs),
        map_join_chain (min x) (fun _ _ le => min_le_min le_rfl le) S hs⟩
  · rintro ⟨contract, idem, _⟩
    apply finiteWeak
    · intro x hx
      obtain ⟨i,rfl⟩ := full_interval x hx
      rw [map_commutes, map_commutes, idem]
      exact ⟨in_interval _, (below_equiv _ _).mpr (contract i), rfl⟩
    · intro x hx y hy
      obtain ⟨i,rfl⟩ := full_interval x hx
      obtain ⟨j,rfl⟩ := full_interval y hy
      apply dot_inj
      clear hx hy
      revert i j
      decide +kernel
    · intro x hx y hy z hz
      obtain ⟨i,rfl⟩ := full_interval x hx
      obtain ⟨j,rfl⟩ := full_interval y hy
      obtain ⟨k,rfl⟩ := full_interval z hz
      apply dot_inj
      clear hx hy hz
      revert i j k
      decide +kernel

end Sub.S7524
