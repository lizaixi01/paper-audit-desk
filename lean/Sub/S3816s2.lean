import Mathlib
import Audit.A3816
import Audit.A3816s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3816.claim_2 ↔ Audit.A3816s2.claim_1 := by
  let e : Audit.A3816.HlFigurePoint ≃ Audit.A3816s2.FigureAssignment :=
    { toFun := fun p => ⟨p.a,p.b,p.c,p.d,p.u,p.w⟩
      invFun := fun p => ⟨p.a,p.b,p.c,p.d,p.u,p.w⟩
      left_inv := fun p => by cases p; rfl
      right_inv := fun p => by cases p; rfl }
  let ne : {p : Audit.A3816.HlFigurePoint // Audit.A3816.hlNormalizedLeft p} ≃
      {p : Audit.A3816s2.FigureAssignment // Audit.A3816s2.normalized p} :=
    { toFun := fun p => ⟨e p.val, p.property⟩
      invFun := fun p => ⟨e.symm p.val, p.property⟩
      left_inv := fun p => Subtype.ext (e.left_inv p.val)
      right_inv := fun p => Subtype.ext (e.right_inv p.val) }
  unfold Audit.A3816.claim_2 Audit.A3816.hlPrintedColorFigure Audit.A3816s2.claim_1
  constructor
  · rintro ⟨hc,hcol,⟨p,hp,ha,hb⟩,hn⟩
    refine ⟨?_, ?_, ⟨e p,hp,ha,hb⟩, ?_⟩
    · rw [← Nat.card_congr ne]
      exact hc
    · intro q hq
      exact hcol (e.symm q) hq
    · rintro ⟨q,hq,hr⟩
      exact hn ⟨e.symm q,hq,hr⟩
  · rintro ⟨hc,hcol,⟨q,hq,ha,hb⟩,hn⟩
    refine ⟨?_, ?_, ⟨e.symm q,hq,ha,hb⟩, ?_⟩
    · rw [Nat.card_congr ne]
      exact hc
    · intro p hp
      exact hcol (e p) hp
    · rintro ⟨p,hp,hr⟩
      exact hn ⟨e p,hp,hr⟩

end Sub.S3816s2
