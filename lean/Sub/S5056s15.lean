import Mathlib
import Audit.A5056
import Audit.A5056s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5056s15

-- Revalidation of the structural proof in Sub.S7670 originally submitted by Cicardo4657.
open Audit.A5056 Audit.A5056s15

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

theorem split_low {L : Type} [Lattice L] [BoundedOrder L] (a : L) :
    splitLow a ↔ (∀ x y, unrelated x a → ⊥ < y → y ≤ a → unrelated x y) := by
  constructor
  · intro h x y hx by' ya
    have e := h x hx y by' ya
    exact ⟨e.2,e.1⟩
  intro h x hx y by' ya
  have e := h x y hx by' ya
  exact ⟨e.2,e.1⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5056.claim_15 ↔ Audit.A5056s15.claim_1 := by
  constructor
  · intro h L inst bo a ha ht V v
    rw [global_laws,← split_low]
    exact h L a V ⟨ha,ht⟩ ((translate_laws (A:=Low a) bot_le).mp v)
  intro h L inst bo a V ma v
  have e := h L a ma.1 ma.2 V ((translate_laws (A:=Low a) bot_le).mpr v)
  rw [global_laws,← split_low] at e
  exact e

end Sub.S5056s15
