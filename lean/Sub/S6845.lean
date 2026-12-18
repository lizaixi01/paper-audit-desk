import Audit.A4800
import Audit.A4800s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6845

private lemma uni_top_iff {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) :
    Audit.A4800.Uni (⊤ : L) T ↔ Audit.A4800s1.IsTNorm T := by
  constructor
  · intro h
    refine ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => h.assoc x trivial y trivial z trivial,
      fun x y z hxy => h.toRegular.incL trivial trivial trivial hxy,
      fun x y z hyz => h.inc x trivial y trivial z trivial hyz,
      fun x => h.unit x trivial⟩
  · rintro ⟨hcomm, hassoc, _, hincR, hunit⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial,
      fun x _ y _ => hcomm x y,
      fun x _ y _ z _ => hassoc x y z⟩,
      fun x _ y _ z _ hyz => hincR x y z hyz⟩,
      trivial,
      fun x _ => hunit x⟩

private lemma uni_bot_iff {L : Type} [Lattice L] [BoundedOrder L] (S : L → L → L) :
    Audit.A4800.Uni (⊥ : L) S ↔ Audit.A4800s1.IsTConorm S := by
  constructor
  · intro h
    refine ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => h.assoc x trivial y trivial z trivial,
      fun x y z hxy => h.toRegular.incL trivial trivial trivial hxy,
      fun x y z hyz => h.inc x trivial y trivial z trivial hyz,
      fun x => h.unit x trivial⟩
  · rintro ⟨hcomm, hassoc, _, hincR, hunit⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial,
      fun x _ y _ => hcomm x y,
      fun x _ y _ z _ => hassoc x y z⟩,
      fun x _ y _ z _ hyz => hincR x y z hyz⟩,
      trivial,
      fun x _ => hunit x⟩

theorem solution : Audit.A4800.claim_1 ↔ Audit.A4800s1.claim_1 := by
  constructor
  · intro h L _ _
    obtain ⟨⟨hT, hTmax⟩, ⟨hS, hSmin⟩⟩ := h L
    exact ⟨⟨(uni_top_iff _).mp hT, fun T hTN => hTmax T ((uni_top_iff T).mpr hTN)⟩,
      ⟨(uni_bot_iff _).mp hS, fun S hSC => hSmin S ((uni_bot_iff S).mpr hSC)⟩⟩
  · intro h L _ _
    obtain ⟨⟨hT, hTmax⟩, ⟨hS, hSmin⟩⟩ := h L
    exact ⟨⟨(uni_top_iff _).mpr hT, fun T hTN => hTmax T ((uni_top_iff T).mp hTN)⟩,
      ⟨(uni_bot_iff _).mpr hS, fun S hSC => hSmin S ((uni_bot_iff S).mp hSC)⟩⟩

end Sub.S6845
