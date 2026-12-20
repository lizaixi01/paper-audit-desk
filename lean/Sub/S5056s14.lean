import Mathlib
import Audit.A5056
import Audit.A5056s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5056s14

-- Revalidation of the structural proof in Sub.S7668 originally submitted by Cicardo4657.
open Audit.A5056 Audit.A5056s14

theorem translate_laws {L : Type} [PartialOrder L] {A : Set L} {e : L} {F : Bin L}
    (mem : e ∈ A) : opOn (fun x => x ∈ A) e F ↔ Neutral A e F := by
  constructor
  · rintro ⟨closure,comm,assoc,inc,unit⟩
    refine ⟨⟨⟨fun x i y j => closure _ _ i j,fun x i y j => comm _ _ i j,
      fun x i y j z k => assoc _ _ _ i j k⟩,?_⟩,mem,fun x i => unit _ i⟩
    intro x i y j z k l
    rw [comm _ _ i j,comm x z i k]
    exact inc _ _ _ j k i l
  intro p
  exact ⟨fun x y i j => p.mul _ i _ j,fun x y i j => p.comm _ i _ j,
    fun x y z i j k => p.assoc _ i _ j _ k,fun x y z i j k => p.toRegular.incL i j k,
    fun x i => p.unit _ i⟩

theorem global_laws {L : Type} [PartialOrder L] (e : L) (F : Bin L) :
    opOn (fun _ => True) e F ↔ Uni e F := translate_laws (A:=Set.univ) (Set.mem_univ _)

theorem split_high {L : Type} [Lattice L] [BoundedOrder L] (b : L) :
    splitLow (L:=Lᵒᵈ) b ↔ (∀ x y, unrelated x b → b ≤ y → y < ⊤ → unrelated x y) := by
  constructor
  · exact fun h x y hx by' yt => h x ⟨hx.2,hx.1⟩ y yt by'
  exact fun h x hx y yt by' => h x y ⟨hx.2,hx.1⟩ by' yt

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5056.claim_14 ↔ Audit.A5056s14.claim_1 := by
  constructor
  · intro h L inst bo b hb ht V v
    rw [global_laws,← split_high]
    exact h L b V ⟨hb,ht⟩ ((translate_laws (A:=High b) le_top).mp v)
  intro h L inst bo b V mb v
  have e := h L b mb.1 mb.2 V ((translate_laws (A:=High b) le_top).mpr v)
  rw [global_laws,← split_high] at e
  exact e

end Sub.S5056s14
