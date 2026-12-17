import Mathlib
import Audit.A4907
import Audit.A4907s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s21

private theorem uninormAgreement {L : Type} [Lattice L] (e : L) (U : L → L → L) :
    Audit.A4907.Uni e U ↔ Audit.A4907s21.isUninormAt e U := by
  constructor
  · intro h
    have hc : ∀ x y, U x y = U y x := fun x y => h.comm x trivial y trivial
    refine ⟨hc, fun x y z => (h.assoc x trivial y trivial z trivial).symm, ?_, ?_,
      fun x => h.unit x trivial⟩
    · intro x y z hxy
      rw [hc x z, hc y z]
      exact h.inc z trivial x trivial y trivial hxy
    · intro x y z hxy
      exact h.inc z trivial x trivial y trivial hxy
  · rintro ⟨hc,ha,_,hr,hu⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => hc x y,
      fun x _ y _ z _ => (ha x y z).symm⟩,
      fun x _ y _ z _ h => hr y z x h⟩, trivial, fun x _ => hu x⟩

theorem solution : Audit.A4907.claim_21 ↔ Audit.A4907s21.claim_1 := by
  simp only [Audit.A4907.claim_21, Audit.A4907s21.claim_1, Audit.A4907.middle,
    Audit.A4907.maxZone, Audit.A4907.minZone, Audit.A4907.minReverse, Audit.A4907.maxReverse,
    Audit.A4907.maxStar, Audit.A4907.minStar, uninormAgreement, Set.subset_def, Set.mem_union,
    Set.mem_setOf_eq, forall_and, bot_lt_iff_ne_bot, lt_top_iff_ne_top, and_imp]

end Sub.S4907s21
