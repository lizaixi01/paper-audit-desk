import Audit.A4150
import Audit.A4150s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6228

private lemma normOn_above_iff {L : Type} [Lattice L] [BoundedOrder L] (a : L) (T : L → L → L) :
    Audit.A4150.NormOn (Audit.A4150.above a) ⊤ T ↔ Audit.A4150s3.isTNormOn a ⊤ T := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y hax _ hay _
      exact ⟨h.closed hax hay, le_top⟩
    · intro x y hax _ hay _
      exact h.comm hax hay
    · intro x y z hax _ hay _ haz _
      exact h.assoc hax hay haz
    · intro x y z hax _ hay _ haz _ hxy
      exact (h.mono hax hay haz hxy).1
    · intro x hax _
      exact h.unit hax
  · rintro ⟨hcl, hcomm, hassoc, hmono, hunit⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y hx hy
      exact (hcl x y hx le_top hy le_top).1
    · intro x y hx hy
      exact hcomm x y hx le_top hy le_top
    · intro x y z hx hy hz
      exact hassoc x y z hx le_top hy le_top hz le_top
    · intro x y z hx hy hz hxy
      refine ⟨hmono x y z hx le_top hy le_top hz le_top hxy, ?_⟩
      rw [hcomm z x hz le_top hx le_top, hcomm z y hz le_top hy le_top]
      exact hmono x y z hx le_top hy le_top hz le_top hxy
    · intro x hx
      exact hunit x hx le_top

private lemma normOn_below_iff {L : Type} [Lattice L] [BoundedOrder L] (a : L) (T : L → L → L) :
    Audit.A4150.NormOn (Audit.A4150.below a) a T ↔ Audit.A4150s3.isTNormOn ⊥ a T := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y _ hxa _ hya
      exact ⟨bot_le, h.closed hxa hya⟩
    · intro x y _ hxa _ hya
      exact h.comm hxa hya
    · intro x y z _ hxa _ hya _ hza
      exact h.assoc hxa hya hza
    · intro x y z _ hxa _ hya _ hza hxy
      exact (h.mono hxa hya hza hxy).1
    · intro x _ hxa
      exact h.unit hxa
  · rintro ⟨hcl, hcomm, hassoc, hmono, hunit⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y hx hy
      exact (hcl x y bot_le hx bot_le hy).2
    · intro x y hx hy
      exact hcomm x y bot_le hx bot_le hy
    · intro x y z hx hy hz
      exact hassoc x y z bot_le hx bot_le hy bot_le hz
    · intro x y z hx hy hz hxy
      refine ⟨hmono x y z bot_le hx bot_le hy bot_le hz hxy, ?_⟩
      rw [hcomm z x bot_le hz bot_le hx, hcomm z y bot_le hz bot_le hy]
      exact hmono x y z bot_le hx bot_le hy bot_le hz hxy
    · intro x hx
      exact hunit x bot_le hx

private lemma normOn_univ_iff {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) :
    Audit.A4150.NormOn Audit.A4150.univP ⊤ T ↔ Audit.A4150s3.isTNorm T := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y _ _ _ _
      exact ⟨bot_le, le_top⟩
    · intro x y _ _ _ _
      exact h.comm trivial trivial
    · intro x y z _ _ _ _ _ _
      exact h.assoc trivial trivial trivial
    · intro x y z _ _ _ _ _ _ hxy
      exact (h.mono trivial trivial trivial hxy).1
    · intro x _ _
      exact h.unit trivial
  · rintro ⟨_, hcomm, hassoc, hmono, hunit⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro _ _ _ _
      trivial
    · intro x y _ _
      exact hcomm x y bot_le le_top bot_le le_top
    · intro x y z _ _ _
      exact hassoc x y z bot_le le_top bot_le le_top bot_le le_top
    · intro x y z _ _ _ hxy
      refine ⟨hmono x y z bot_le le_top bot_le le_top bot_le le_top hxy, ?_⟩
      rw [hcomm z x bot_le le_top bot_le le_top, hcomm z y bot_le le_top bot_le le_top]
      exact hmono x y z bot_le le_top bot_le le_top bot_le le_top hxy
    · intro x _
      exact hunit x bot_le le_top

private lemma separated31_iff_condII {L : Type} [Lattice L] [BoundedOrder L] (a : L) :
    Audit.A4150.separated31 a ↔ Audit.A4150s3.condII a := by
  constructor
  · intro h x
    refine ⟨fun hx y hay hyt => ?_, fun hx y hyb hya => ?_⟩
    · exact (h x hx).1 y ⟨hay, hyt⟩
    · exact (h x hx).2 y hyb hya
  · intro h x hx
    refine ⟨fun y hy => ?_, fun y hyb hya => ?_⟩
    · exact (h x).1 hx y hy.1 hy.2
    · exact (h x).2 hx y hyb hya

theorem solution : Audit.A4150.claim_3 ↔ Audit.A4150s3.claim_1 := by
  constructor
  · intro h L _ _ a hbot htop T1 T2 hT1 hT2
    have heq := h L a ⟨hbot, htop⟩ T1 T2
      ((normOn_above_iff a T1).mpr hT1)
      ((normOn_below_iff a T2).mpr hT2)
    have hsum : Audit.A4150.sum31 a T1 T2 = Audit.A4150s3.samingerSum a T1 T2 := rfl
    rw [hsum] at heq
    exact (normOn_univ_iff _).symm.trans (heq.trans (separated31_iff_condII a))
  · intro h L _ _ a ha T1 T2 hT1 hT2
    have heq := h L a ha.1 ha.2 T1 T2
      ((normOn_above_iff a T1).mp hT1)
      ((normOn_below_iff a T2).mp hT2)
    have hsum : Audit.A4150.sum31 a T1 T2 = Audit.A4150s3.samingerSum a T1 T2 := rfl
    rw [hsum]
    exact (normOn_univ_iff _).trans (heq.trans (separated31_iff_condII a).symm)

end Sub.S6228
