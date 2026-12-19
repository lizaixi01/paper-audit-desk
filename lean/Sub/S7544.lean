import Mathlib
import Audit.A4765
import Audit.A4765s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7544

open Audit.A4765 Audit.A4765s46

theorem norm_equiv {L : Type} [Lattice L] {a b : L} {P : Bin L} (ab : a ≤ b) :
    onTN (Set.Icc a b) b P ↔ intervalNorm a b P := by
  constructor
  · rintro ⟨⟨closed,mono,comm,assoc,_⟩,_,unit⟩
    exact ⟨unit, fun x hx y hy => ⟨closed x hx y hy, comm x hx y hy,
      fun z hz => ⟨mono x hx y hy z hz, assoc x hx y hy z hz⟩⟩⟩
  · rintro ⟨unit,prop⟩
    have hb : b ∈ Set.Icc a b := ⟨ab,le_rfl⟩
    have bound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, P x y ≤ x := by
      intro x hx y hy
      have h := ((prop x hx y hy).2.2 b hb).1 hy.2
      rwa [(prop x hx b hb).2.1, unit x hx] at h
    refine ⟨⟨fun x hx y hy => (prop x hx y hy).1,
      fun x hx y hy z hz => ((prop x hx y hy).2.2 z hz).1,
      fun x hx y hy => (prop x hx y hy).2.1,
      fun x hx y hy z hz => ((prop x hx y hy).2.2 z hz).2, ?_⟩,hb,unit⟩
    intro x hx y hy
    exact le_inf (bound x hx y hy) ((prop x hx y hy).2.1.le.trans (bound y hy x hx))

theorem solution : Audit.A4765.claim_46 ↔ Audit.A4765s46.claim_1 := by
  constructor
  · intro h L inst bounds I order a b P ab disjoint laws
    let G : Pieces L I := ⟨a,b,P⟩
    have hg : G.dataOK := ⟨fun i => ⟨ab i,(norm_equiv (ab i)).mpr (laws i)⟩, disjoint⟩
    obtain ⟨W,ok,unique⟩ := h L I G hg
    refine ⟨W,?_,?_⟩
    · intro x y
      obtain ⟨main,away⟩ := ok x (Set.mem_univ _) y (Set.mem_univ _)
      exact ⟨fun i hx hy => main i ⟨hx,hy⟩, fun none => away (fun i hi => none ⟨i,hi⟩)⟩
    · intro T ht
      apply unique
      intro x _ y _
      exact ⟨fun i hi => (ht x y).1 i hi.1 hi.2,
        fun none => (ht x y).2 (fun ex => by obtain ⟨i,hi⟩ := ex; exact none i hi)⟩
  · intro h L I inst bounds order G hg
    obtain ⟨T,ok,unique⟩ := h L I G.a G.b G.r (fun i => (hg.1 i).1) hg.2
      (fun i => (norm_equiv (hg.1 i).1).mp (hg.1 i).2)
    refine ⟨T,?_,?_⟩
    · intro x _ y _
      exact ⟨fun i hi => (ok x y).1 i hi.1 hi.2,
        fun none => (ok x y).2 (fun ex => by obtain ⟨i,hi⟩ := ex;exact none i hi)⟩
    · intro W hw
      apply unique
      intro x y
      obtain ⟨main,away⟩ := hw x (Set.mem_univ _) y (Set.mem_univ _)
      exact ⟨fun i hx hy => main i ⟨hx,hy⟩,fun none => away (fun i hi => none ⟨i,hi⟩)⟩

end Sub.S7544
