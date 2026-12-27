import Audit.A9802
import Audit.A9802s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9991

open Audit.A9802 Audit.A9802s3

theorem sameChart (C : Chart 9) (j m : Fin 9 → Fin 9 → Fin 9)
    (hj : ∀ a b, C.j a b = j a b) (hm : ∀ a b, C.m a b = m a b) (ht : C.peak = 8) :
    (¬distributive (Dot C) ∧ ¬J (⊤ : Dot C)) ↔ nonDistAndTop j m := by
  classical
  constructor
  · rintro ⟨hd,hp⟩
    constructor
    · by_contra he
      apply hd
      intro c a b
      apply dot_inj
      change C.m c.id (C.j a.id b.id) = C.j (C.m c.id a.id) (C.m c.id b.id)
      simp only [hj,hm]
      exact Classical.byContradiction fun hn => he ⟨c.id,a.id,b.id,hn⟩
    · by_contra he
      apply hp
      intro a b hab
      have hv := congrArg Dot.id hab
      change C.j a.id b.id = C.peak at hv
      rw [hj,ht] at hv
      by_cases ha : a = ⊤
      · exact .inl ha
      · right
        by_contra hb
        exact he ⟨a.id,b.id,fun e => ha (dot_inj (e.trans ht.symm)),
          fun e => hb (dot_inj (e.trans ht.symm)),hv⟩
  · rintro ⟨⟨c,a,b,hn⟩,⟨x,y,hx,hy,hv⟩⟩
    constructor
    · intro h
      apply hn
      have hh := congrArg Dot.id (h ⟨c⟩ ⟨a⟩ ⟨b⟩)
      change C.m c (C.j a b) = C.j (C.m c a) (C.m c b) at hh
      simpa only [hj,hm] using hh
    · intro h
      have he : (⟨x⟩ : Dot C) ⊔ ⟨y⟩ = ⊤ := by
        apply dot_inj
        change C.j x y = C.peak
        rw [hj,hv,ht]
      rcases h _ _ he with e|e
      · exact hx ((congrArg Dot.id e).trans ht)
      · exact hy ((congrArg Dot.id e).trans ht)

theorem solution : Audit.A9802.claim_3 ↔ Audit.A9802s3.claim_1 :=
  and_congr
    (sameChart fig1 sJoin sMeet (by decide +kernel) (by decide +kernel) rfl)
    (sameChart fig1star rightSup rightInf (by decide +kernel) (by decide +kernel) rfl)

end Sub.S9991
