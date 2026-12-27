import Audit.A9802
import Audit.A9802s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9986

open Audit.A9802 Audit.A9802s2

theorem joinsAgree : ∀ x y : Fin 9, fig1star.j x y = rightSup x y := by decide +kernel

theorem meetsAgree : ∀ x y : Fin 9, fig1star.m x y = rightInf x y := by decide +kernel

theorem peakMeet (c : Fin 9) : rightInf c 8 = c := by
  rw [← meetsAgree]
  exact congrArg Dot.id (inf_top_eq (⟨c⟩ : Dot fig1star))

theorem solution : Audit.A9802.claim_2 ↔ Audit.A9802s2.claim_1 := by
  constructor
  · intro old c a b hab
    have he : (⟨a⟩ : Dot fig1star) ⊔ ⟨b⟩ = ⊤ := by
      change (Dot.mk (C := fig1star) (fig1star.j a b)) = ⟨8⟩
      rw [joinsAgree, hab]
    have hu := congrArg Dot.id (old ⟨a⟩ ⟨b⟩ he ⟨c⟩)
    change c = fig1star.j (fig1star.m c a) (fig1star.m c b) at hu
    rw [hab, peakMeet, ← joinsAgree, ← meetsAgree, ← meetsAgree]
    exact hu
  · intro alt a b hab c
    have he := congrArg Dot.id hab
    change fig1star.j a.id b.id = (8 : Fin 9) at he
    rw [joinsAgree] at he
    have hu := alt c.id a.id b.id he
    rw [he, peakMeet] at hu
    apply dot_inj
    change c.id = fig1star.j (fig1star.m c.id a.id) (fig1star.m c.id b.id)
    rwa [joinsAgree, meetsAgree, meetsAgree]

end Sub.S9986
