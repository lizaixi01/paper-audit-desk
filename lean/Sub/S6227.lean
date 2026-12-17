import Audit.A4150
import Audit.A4150s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6227

private lemma normOn_iff_isTNormOn {L : Type} [Lattice L] (a b : L) (T : L → L → L) :
    Audit.A4150.NormOn (Audit.A4150.opInterval a b) b T ↔
      Audit.A4150s1.isTNormOn a b T := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y hax hxb hay hyb
      exact h.closed ⟨hax, hxb⟩ ⟨hay, hyb⟩
    · intro x y hax hxb hay hyb
      exact h.comm ⟨hax, hxb⟩ ⟨hay, hyb⟩
    · intro x y z hax hxb hay hyb haz hzb
      exact h.assoc ⟨hax, hxb⟩ ⟨hay, hyb⟩ ⟨haz, hzb⟩
    · intro x y z hax hxb hay hyb haz hzb hxy
      exact (h.mono ⟨hax, hxb⟩ ⟨hay, hyb⟩ ⟨haz, hzb⟩ hxy).1
    · intro x hax hxb
      exact h.unit ⟨hax, hxb⟩
  · rintro ⟨hcl, hcomm, hassoc, hmono, hunit⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y hx hy
      exact hcl x y hx.1 hx.2 hy.1 hy.2
    · intro x y hx hy
      exact hcomm x y hx.1 hx.2 hy.1 hy.2
    · intro x y z hx hy hz
      exact hassoc x y z hx.1 hx.2 hy.1 hy.2 hz.1 hz.2
    · intro x y z hx hy hz hxy
      refine ⟨hmono x y z hx.1 hx.2 hy.1 hy.2 hz.1 hz.2 hxy, ?_⟩
      rw [hcomm z x hz.1 hz.2 hx.1 hx.2, hcomm z y hz.1 hz.2 hy.1 hy.2]
      exact hmono x y z hx.1 hx.2 hy.1 hy.2 hz.1 hz.2 hxy
    · intro x hx
      exact hunit x hx.1 hx.2

theorem solution : Audit.A4150.claim_1 ↔ Audit.A4150s1.claim_1 := by
  constructor
  · intro h L _ _ a b hab
    obtain ⟨hm, hd, hall⟩ := h L a b hab
    refine ⟨(normOn_iff_isTNormOn a b _).mp hm, (normOn_iff_isTNormOn a b _).mp hd, ?_⟩
    intro T hT
    obtain ⟨hzero, hbound⟩ := hall T ((normOn_iff_isTNormOn a b T).mpr hT)
    refine ⟨fun x hax hxb => hzero x ⟨hax, hxb⟩, ?_⟩
    intro x y hax hxb hay hyb
    exact hbound x y ⟨hax, hxb⟩ ⟨hay, hyb⟩
  · intro h L _ _ a b hab
    obtain ⟨hm, hd, hall⟩ := h L a b hab
    refine ⟨(normOn_iff_isTNormOn a b _).mpr hm, (normOn_iff_isTNormOn a b _).mpr hd, ?_⟩
    intro T hT
    obtain ⟨hzero, hbound⟩ := hall T ((normOn_iff_isTNormOn a b T).mp hT)
    refine ⟨fun x hx => hzero x hx.1 hx.2, ?_⟩
    intro x y hx hy
    exact hbound x y hx.1 hx.2 hy.1 hy.2

end Sub.S6227
