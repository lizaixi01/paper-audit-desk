import Audit.A9802
import Audit.A9802s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9969

open Audit.A9802 Audit.A9802s1

theorem joinsAgree : ∀ x y : Fin 9, fig1.j x y = sJoin x y := by decide +kernel

theorem meetsAgree : ∀ x y : Fin 9, fig1.m x y = sMeet x y := by decide +kernel

theorem peakMeet (c : Fin 9) : sMeet c 8 = c := by
  rw [← meetsAgree]
  exact congrArg Dot.id (inf_top_eq (⟨c⟩ : Dot fig1))

theorem solution : Audit.A9802.claim_1 ↔ Audit.A9802s1.claim_1 := by
  constructor
  · intro old c a b hab
    have he : (⟨a⟩ : Dot fig1) ⊔ ⟨b⟩ = ⊤ := by
      change (Dot.mk (C := fig1) (fig1.j a b)) = ⟨8⟩
      rw [joinsAgree, hab]
    have hu := congrArg Dot.id (old ⟨a⟩ ⟨b⟩ he ⟨c⟩)
    change c = fig1.j (fig1.m c a) (fig1.m c b) at hu
    rw [hab, peakMeet, ← joinsAgree, ← meetsAgree, ← meetsAgree]
    exact hu
  · intro alt a b hab c
    have he := congrArg Dot.id hab
    change fig1.j a.id b.id = (8 : Fin 9) at he
    rw [joinsAgree] at he
    have hu := alt c.id a.id b.id he
    rw [he, peakMeet] at hu
    apply dot_inj
    change c.id = fig1.j (fig1.m c.id a.id) (fig1.m c.id b.id)
    rwa [joinsAgree, meetsAgree, meetsAgree]

end Sub.S9969
