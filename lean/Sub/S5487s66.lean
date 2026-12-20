import Mathlib
import Audit.A5487
import Audit.A5487s66

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5487s66

open Audit.A5487
open scoped ENNReal

private theorem lawRead (f : ℝ≥0∞ → U) :
    DCond f ↔ Audit.A5487s66.distLaw f := by
  unfold DCond Audit.A5487s66.distLaw
  constructor
  · rintro ⟨hm,h0,hT,hc⟩
    exact ⟨h0,hT,hm,fun t ht => hc t ht.1 ht.2⟩
  · rintro ⟨h0,hT,hm,hc⟩
    exact ⟨hm,h0,hT,fun t ht hT' => hc t ⟨ht,hT'⟩⟩

private theorem normRead (T : Op) : Tri T ↔ Audit.A5487s66.opLaw 1 T := by
  unfold Audit.A5487s66.opLaw
  constructor
  · intro h
    exact ⟨fun x => (h.comm _ _).trans (h.one x),h.comm,fun x y z => (h.assoc x y z).symm,
      fun x _ _ hab => h.mono le_rfl hab,fun y _ _ hab => h.mono hab le_rfl⟩
  · rintro ⟨hu,hc,ha,hm1,hm2⟩
    exact ⟨⟨fun x => (hc _ _).trans (hu x),hc,
      fun h1 h2 => (hm2 _ h1).trans (hm1 _ h2)⟩,fun x y z => (ha x y z).symm⟩

private theorem tauRead (T : Op) (F G : Ddf) :
    tau sumL T F G = Audit.A5487s66.tau T F.val G.val := by
  funext x
  unfold tau Audit.A5487s66.tau sumL
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
    exact le_sSup ⟨u,v,huv,rfl⟩
  · apply sSup_le
    rintro _ ⟨u,v,huv,rfl⟩
    exact le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5487.claim_66 ↔ Audit.A5487s66.claim_1 := by
  unfold Audit.A5487.claim_66 Audit.A5487s66.claim_1
  constructor
  · intro h T ht hc f g hf hg hfg
    let F : Ddf := ⟨f,(lawRead f).mpr hf⟩
    let G : Ddf := ⟨g,(lawRead g).mpr hg⟩
    have z := h T ((normRead T).mpr ht) hc F G hfg
    rw [tauRead] at z
    exact z
  · intro h T ht hc F G hfg
    rw [tauRead]
    exact h T ((normRead T).mp ht) hc F.val G.val ((lawRead F.val).mp F.property)
      ((lawRead G.val).mp G.property) hfg

end Sub.S5487s66
