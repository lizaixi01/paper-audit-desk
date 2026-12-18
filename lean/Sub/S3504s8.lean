import Audit.A3504
import Audit.A3504s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3504s8

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3504.claim_8 ↔ Audit.A3504s8.claim_1 := by
  unfold Audit.A3504.claim_8 Audit.A3504s8.claim_1
  constructor
  · rintro ⟨joint, rocU, rocF, risk⟩
    refine ⟨joint, ?_⟩
    intro fair
    cases fair
    · constructor
      · intro p hp hf
        obtain ⟨q, hq, ht, h0, h1⟩ := rocU p hp.1 hp.2
        exact ⟨q, ⟨hq, ht, True.intro⟩, h0, h1⟩
      · intro ell
        obtain ⟨q, hq, ht, hmin⟩ := (risk ell).1
        exact ⟨q, ⟨hq, ht, True.intro⟩, fun p hp _ => hmin p hp.1 hp.2⟩
    · constructor
      · intro p hp hf
        obtain ⟨q, hq, ht, hfair, h0, h1⟩ := rocF p hp.1 hp.2 hf
        exact ⟨q, ⟨hq, ht, hfair⟩, h0, h1⟩
      · intro ell
        obtain ⟨q, hq, ht, hfair, hmin⟩ := (risk ell).2
        exact ⟨q, ⟨hq, ht, hfair⟩, fun p hp hf => hmin p hp.1 hp.2 hf⟩
  · rintro ⟨joint, h⟩
    have hu := h false
    have hf := h true
    refine ⟨joint, ?_, ?_, ?_⟩
    · intro p hp hd
      obtain ⟨q, hq, h0, h1⟩ := hu.1 p ⟨hp, hd⟩ True.intro
      exact ⟨q, hq.1, hq.2.1, h0, h1⟩
    · intro p hp hd hpF
      obtain ⟨q, hq, h0, h1⟩ := hf.1 p ⟨hp, hd⟩ hpF
      exact ⟨q, hq.1, hq.2.1, hq.2.2, h0, h1⟩
    · intro ell
      obtain ⟨q, hq, hmin⟩ := hu.2 ell
      obtain ⟨q', hq', hmin'⟩ := hf.2 ell
      exact ⟨⟨q, hq.1, hq.2.1, fun p hp hd => hmin p ⟨hp, hd⟩ True.intro⟩,
        ⟨q', hq'.1, hq'.2.1, hq'.2.2, fun p hp hd hpF => hmin' p ⟨hp, hd⟩ hpF⟩⟩

end Sub.S3504s8
