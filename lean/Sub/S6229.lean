import Audit.A4150
import Audit.A4150s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6229

private lemma normOn_above_iff {L : Type} [Lattice L] [BoundedOrder L] (a : L) (T : L → L → L) :
    Audit.A4150.NormOn (Audit.A4150.above a) ⊤ T ↔ Audit.A4150s10.isTNormOn a ⊤ T := by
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

private lemma normOn_univ_iff {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) :
    Audit.A4150.NormOn Audit.A4150.univP ⊤ T ↔ Audit.A4150s10.isTNorm T := by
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

private lemma partition4 {L : Type} [Lattice L] [BoundedOrder L] (a x : L) :
    x = ⊤ ∨ (a ≤ x ∧ x < ⊤) ∨ x < a ∨ Audit.A4150s10.incomp x a := by
  by_cases htop : x = ⊤
  · exact Or.inl htop
  · by_cases hax : a ≤ x
    · exact Or.inr (Or.inl ⟨hax, lt_of_le_of_ne le_top htop⟩)
    · by_cases hxa : x ≤ a
      · exact Or.inr (Or.inr (Or.inl (lt_of_le_of_ne hxa (fun h => hax h.symm.le))))
      · exact Or.inr (Or.inr (Or.inr ⟨hxa, hax⟩))

private lemma sum52_eq_cor2Op {L : Type} [Lattice L] [BoundedOrder L]
    (a : L) (T1 : L → L → L) :
    Audit.A4150.sum52 a T1 = Audit.A4150s10.cor2Op a T1 := by
  funext x y
  unfold Audit.A4150.sum52 Audit.A4150s10.cor2Op Audit.A4150.offAxis Audit.A4150s10.incomp
    Audit.A4150.highPart
  convert rfl

private lemma eySum_drastic_eq_cor2Op {L : Type} [Lattice L] [BoundedOrder L]
    (a : L) (T1 : L → L → L) (x y : L) :
    Audit.A4150s10.eySum a T1 (Audit.A4150s10.drasticOn ⊥ a) x y =
      Audit.A4150s10.cor2Op a T1 x y := by
  unfold Audit.A4150s10.eySum Audit.A4150s10.cor2Op Audit.A4150s10.drasticOn
  rcases partition4 a x with rfl | ⟨hax, hxt⟩ | hxa | ⟨hxna, hanx⟩ <;>
  rcases partition4 a y with rfl | ⟨hay, hyt⟩ | hya | ⟨hyna, hany⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hax, hxt, hay, hyt, hxt.ne, hyt.ne, not_lt_of_ge hax, not_lt_of_ge hay,
      Audit.A4150s10.incomp]
  · have hnt : y ≠ ⊤ := fun h => by subst h; exact not_lt_of_ge le_top hya
    have hinf' : x ⊓ y = y := inf_eq_right.mpr (le_trans hya.le hax)
    simp [hax, hxt, hya, hya.le, hxt.ne, hnt, not_lt_of_ge hax, not_le_of_gt hya,
      Audit.A4150s10.incomp, hinf']
  · have hnt : y ≠ ⊤ := fun h => by subst h; exact hany le_top
    have hny : ¬ y < a := fun h => hyna h.le
    have hxinf : x ⊓ a = a := inf_eq_right.mpr hax
    have hinf : x ⊓ y ⊓ a = y ⊓ a := by
      rw [inf_assoc, inf_comm y a, ← inf_assoc, hxinf, inf_comm]
    simp [hax, hxt, hyna, hany, hny, hxt.ne, hnt, not_lt_of_ge hax,
      Audit.A4150s10.incomp, hinf]
  · simp
  · have hnt : x ≠ ⊤ := fun h => by subst h; exact not_lt_of_ge le_top hxa
    have hinf : x ⊓ y ⊓ a = x ⊓ y := by
      rw [inf_eq_left.mpr (le_trans hxa.le hay), inf_eq_left.mpr hxa.le]
    simp [hay, hyt, hxa, hyt.ne, hnt, not_lt_of_ge hay, not_le_of_gt hxa,
      Audit.A4150s10.incomp, hinf]
  · have hntx : x ≠ ⊤ := fun h => by subst h; exact not_lt_of_ge le_top hxa
    have hnty : y ≠ ⊤ := fun h => by subst h; exact not_lt_of_ge le_top hya
    simp [hxa, hya, hxa.ne, hya.ne, hntx, hnty, not_le_of_gt hxa, not_le_of_gt hya]
  · have hntx : x ≠ ⊤ := fun h => by subst h; exact not_lt_of_ge le_top hxa
    have hnty : y ≠ ⊤ := fun h => by subst h; exact hany le_top
    have hny : ¬ y < a := fun h => hyna h.le
    have hxinf : x ⊓ a ≠ a := by
      rw [inf_eq_left.mpr hxa.le]
      exact hxa.ne
    have hyinf : y ⊓ a ≠ a := fun h => hany (h ▸ inf_le_left)
    simp [hxa, hyna, hany, hny, hntx, hnty, not_le_of_gt hxa, Audit.A4150s10.incomp, hxinf, hyinf]
  · simp
  · have hnt : x ≠ ⊤ := fun h => by subst h; exact hanx le_top
    have hnx : ¬ x < a := fun h => hxna h.le
    have hyinf : y ⊓ a = a := inf_eq_right.mpr hay
    have hinf : x ⊓ y ⊓ a = x ⊓ a := by
      rw [inf_assoc, hyinf]
    simp [hay, hyt, hxna, hanx, hnx, hyt.ne, hnt, not_lt_of_ge hay,
      Audit.A4150s10.incomp, hinf]
  · have hntx : x ≠ ⊤ := fun h => by subst h; exact hanx le_top
    have hnty : y ≠ ⊤ := fun h => by subst h; exact not_lt_of_ge le_top hya
    have hnx : ¬ x < a := fun h => hxna h.le
    have hxinf : x ⊓ a ≠ a := fun h => hanx (h ▸ inf_le_left)
    have hyinf : y ⊓ a ≠ a := by
      rw [inf_eq_left.mpr hya.le]
      exact hya.ne
    simp [hya, hxna, hanx, hnx, hntx, hnty, not_le_of_gt hya, Audit.A4150s10.incomp, hxinf, hyinf]
  · have hntx : x ≠ ⊤ := fun h => by subst h; exact hanx le_top
    have hnty : y ≠ ⊤ := fun h => by subst h; exact hany le_top
    have hnx : ¬ x < a := fun h => hxna h.le
    have hny : ¬ y < a := fun h => hyna h.le
    have hxinf : x ⊓ a ≠ a := fun h => hanx (h ▸ inf_le_left)
    have hyinf : y ⊓ a ≠ a := fun h => hany (h ▸ inf_le_left)
    simp [hxna, hanx, hyna, hany, hnx, hny, hntx, hnty, Audit.A4150s10.incomp, hxinf, hyinf]

theorem solution : Audit.A4150.claim_10 ↔ Audit.A4150s10.claim_1 := by
  constructor
  · intro h L _ _ a hbot htop T1 hT1
    have hnorm := h L a ⟨hbot, htop⟩ T1 ((normOn_above_iff a T1).mpr hT1)
    rw [sum52_eq_cor2Op] at hnorm
    exact ⟨eySum_drastic_eq_cor2Op a T1, (normOn_univ_iff _).mp hnorm⟩
  · intro h L _ _ a ha T1 hT1
    have hres := (h L a ha.1 ha.2 T1 ((normOn_above_iff a T1).mp hT1)).2
    rw [sum52_eq_cor2Op]
    exact (normOn_univ_iff _).mpr hres

end Sub.S6229
