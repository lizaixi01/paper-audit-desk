import Mathlib
import Audit.A4765
import Audit.A4765s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4765s22

-- Structural revalidation and bounded table normalization of Sub.S7625 by Cicardo4657.
open Audit.A4765
open Audit.A4765s22

def vertex (i : Fin 10) : D3 := ⟨i⟩

theorem transport_order (i j : Fin 10) :
    vertex i ≤ vertex j ↔ belowL i j := by
  change heThree.le i j = true ↔ i = j ∨ heightL i < heightL j
  change Nat.testBit ((![1023,1022,1020,968,976,992,960,640,768,512] : Fin 10 → ℕ) i) j.val = true ↔ i = j ∨ heightL i < heightL j
  fin_cases i <;> fin_cases j <;> norm_num [heightL, Nat.testBit, Nat.shiftRight_eq_div_pow]

def asSet (S : Finset (Fin 10)) : Set D3 := vertex '' (S : Set (Fin 10))

theorem transport_join (S : Finset (Fin 10)) (j : Fin 10) :
    joinOf S j ↔ vertex j = sSup (asSet S) := by
  constructor
  · rintro ⟨up,least⟩
    apply le_antisymm
    · have hsup (s) (hs : s ∈ S) : vertex s ≤ sSup (asSet S) :=
        le_sSup ⟨s,hs,rfl⟩
      exact (transport_order j (sSup (asSet S)).id).mpr (least _
        (fun s hs => (transport_order _ _).mp (hsup s hs)))
    · refine sSup_le ?_
      rintro y ⟨s,hs,rfl⟩
      exact (transport_order _ _).mpr (up s hs)
  · intro h
    constructor
    · intro s hs
      apply (transport_order _ _).mp
      rw [h]
      exact le_sSup ⟨s,hs,rfl⟩
    · intro u hu
      apply (transport_order _ _).mp
      rw [h]
      refine sSup_le ?_
      rintro y ⟨s,hs,rfl⟩
      exact (transport_order _ _).mpr (hu s hs)

theorem transport_image (S : Finset (Fin 10)) (x : Fin 10) :
    asSet (S.image (Audit.A4765s22.op x)) = table7 (vertex x) '' asSet S := by
  rw [asSet, asSet, Finset.coe_image, Set.image_image, Set.image_image]
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4765.claim_22 ↔ Audit.A4765s22.claim_1 := by
  classical
  constructor
  · rintro ⟨⟨one,mono,comm,assoc⟩,cont⟩
    refine ⟨fun x => congrArg Dot.id (one (vertex x)), ?_,
      fun x y => congrArg Dot.id (comm (vertex x) (vertex y)),
      fun x y z => congrArg Dot.id (assoc (vertex x) (vertex y) (vertex z)), ?_⟩
    · intro x y z h
      exact (transport_order _ _).mp (mono (vertex x) ((transport_order y z).mpr h))
    · intro x S hS j hj
      have ne : (asSet S).Nonempty := by
        obtain ⟨y,hy⟩ := hS
        exact ⟨vertex y,y,hy,rfl⟩
      rw [transport_join, transport_image]
      change table7 (vertex x) (vertex j) = _
      rw [(transport_join _ _).mp hj]
      exact cont (vertex x) (asSet S) ne
  · rintro ⟨one,mono,comm,assoc,cont⟩
    refine ⟨⟨fun x => dot_inj (one x.id), ?_,
      fun x y => dot_inj (comm x.id y.id),
      fun x y z => dot_inj (assoc x.id y.id z.id)⟩, ?_⟩
    · intro x y z hyz
      exact (transport_order _ _).mpr (mono x.id y.id z.id ((transport_order y.id z.id).mp hyz))
    · intro x T hT
      let S := Finset.univ.filter (fun i : Fin 10 => vertex i ∈ T)
      have he : asSet S = T := by
        ext y
        constructor
        · rintro ⟨i,hi,rfl⟩
          exact (Finset.mem_filter.mp hi).2
        · intro hy
          exact ⟨y.id,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
      have ne : S.Nonempty := by
        obtain ⟨y,hy⟩ := hT
        exact ⟨y.id,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
      have hj : joinOf S (sSup T).id := (transport_join _ _).mpr (by rw [he]; rfl)
      have hh := (transport_join _ _).mp (cont x.id S ne _ hj)
      rw [transport_image, he] at hh
      exact hh

end Sub.S4765s22
