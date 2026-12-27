import Audit.A2573
import Audit.A2573s11
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Dedup

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9993

open Audit.A2573 Audit.A2573s11
open scoped Classical

noncomputable def numberCubes {α : Type} (C : Finset (Finset (α × Bool))) (e : α → ℕ) :
    List Cl := C.toList.map fun D => D.toList.map (fun p => (e p.1,p.2))

theorem numberValid {α : Type} (C : Finset (Finset (α × Bool))) (e : α → ℕ) (v : Val) :
    covers (numberCubes C e) v ↔ DisjunctionHolds (v ∘ e) C := by
  constructor
  · rintro ⟨D,hD,h⟩
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hD
    refine ⟨S,Finset.mem_toList.mp hS,?_⟩
    intro l hl
    exact h (e l.1,l.2) (List.mem_map.mpr ⟨l,Finset.mem_toList.mpr hl,rfl⟩)
  · rintro ⟨S,hS,h⟩
    refine ⟨_,List.mem_map.mpr ⟨S,Finset.mem_toList.mpr hS,rfl⟩,?_⟩
    intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact h k (Finset.mem_toList.mp hk)

noncomputable def setsOfList (S : List Cl) : Finset (Finset (ℕ × Bool)) :=
  (S.map fun D => D.toFinset).toFinset

theorem setsValid (S : List Cl) (v : Val) :
    DisjunctionHolds v (setsOfList S) ↔ covers S v := by
  constructor
  · rintro ⟨D,hD,h⟩
    obtain ⟨E,hE,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
    exact ⟨E,hE,fun l hl => h l (List.mem_toFinset.mpr hl)⟩
  · rintro ⟨E,hE,h⟩
    exact ⟨E.toFinset,List.mem_toFinset.mpr (List.mem_map.mpr ⟨E,hE,rfl⟩),
      fun l hl => h l (List.mem_toFinset.mp hl)⟩

theorem solution : Audit.A2573.claim_11 ↔ Audit.A2573s11.claim_1 := by
  constructor
  · intro old α C refutes log sound
    refine ⟨Iff.rfl,?_⟩
    intro hlog hr τ
    let U := C.biUnion fun D => D.image Prod.fst
    let enc := Fintype.equivFin (↥U)
    let e := fun x : α => if h : x ∈ U then (enc ⟨x,h⟩).val else 0
    let v : Val := fun i => if h : i < Fintype.card (↥U)
      then τ (enc.symm ⟨i,h⟩).val else false
    have support (x : α) (hx : x ∈ U) : v (e x) = τ x := by
      dsimp only [e,v]
      rw [dite_eq_left hx, dite_eq_left (enc ⟨x,hx⟩).isLt]
      simp
    have noBad : ¬ ∃ w, ¬ covers (numberCubes C e) w := by
      rintro ⟨w,hw⟩
      exact sound hlog _ hr ⟨w ∘ e,fun hd => hw ((numberValid C e w).mpr hd)⟩
    obtain ⟨D,hD,h⟩ := (numberValid C e v).mp ((old _).mp noBad v)
    refine ⟨D,hD,?_⟩
    intro l hl
    have hx : l.1 ∈ U := Finset.mem_biUnion.mpr ⟨D,hD,Finset.mem_image.mpr ⟨l,hl,rfl⟩⟩
    rw [← support _ hx]
    exact h l hl
  · intro alt S
    constructor
    · intro hn v
      have hc := (alt ℕ (setsOfList S) (fun P => ¬∃ w, P w) True
        (fun _ _ h => h)).2 True.intro
      apply (setsValid S v).mp
      apply hc
      rintro ⟨w,hw⟩
      exact hn ⟨w,fun hg => hw ((setsValid S w).mpr hg)⟩
    · rintro h ⟨v,hv⟩
      exact hv (h v)

end Sub.S9993
