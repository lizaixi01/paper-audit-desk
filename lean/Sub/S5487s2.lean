import Mathlib
import Audit.A5487
import Audit.A5487s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5487s2

open Audit.A5487 Set
open scoped ENNReal

private theorem lawRead (f : ℝ≥0∞ → U) :
    DCond f ↔ Audit.A5487s2.distLaw f := by
  unfold DCond Audit.A5487s2.distLaw
  constructor
  · rintro ⟨hm,h0,hT,hc⟩
    exact ⟨h0,hT,hm,fun t ht => hc t ht.1 ht.2⟩
  · rintro ⟨h0,hT,hm,hc⟩
    exact ⟨hm,h0,hT,fun t ht hT' => hc t ⟨ht,hT'⟩⟩

private theorem leftRead (F : Ddf) (t : ℝ≥0∞) :
    leftD F t = sSup (F.val '' Iio t) := by
  unfold leftD
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun hr => le_sSup ⟨r,hr,rfl⟩
  · apply sSup_le
    rintro _ ⟨r,hr,rfl⟩
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)

private theorem afterRead (F : Ddf) (t : ℝ≥0∞) :
    afterD F t = sInf (F.val '' Ioi t) := by
  unfold afterD
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact iInf_le_of_le r (iInf_le _ hr)
  · exact le_iInf fun r => le_iInf fun hr => sInf_le ⟨r,hr,rfl⟩

private theorem emptyOpen (F : Ddf) (t : ℝ≥0∞) :
    ContinuousOn F (Ioo t t) ↔ StrictMonoOn (Q F) (Ioo (afterD F t) (leftD F t)) := by
  have hle : leftD F t ≤ afterD F t := by
    unfold leftD afterD
    exact iSup_le fun r => iSup_le fun hr => le_iInf fun s => le_iInf fun hs => F.mono (hr.trans hs).le
  rw [Ioo_self,Ioo_eq_empty_of_le hle]
  constructor
  · intro h x hx
    exact (notMem_empty x hx).elim
  · intro _
    exact continuousOn_empty _

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5487.claim_2 ↔ Audit.A5487s2.claim_1 := by
  unfold Audit.A5487.claim_2 Audit.A5487s2.claim_1
  constructor
  · intro h f hf a b hab
    let F : Ddf := ⟨f,(lawRead f).mpr hf⟩
    obtain ⟨hc,ho,hi⟩ := h F
    have ho' : ContinuousOn F (Ioo a b) ↔ StrictMonoOn (Q F) (Ioo (afterD F a) (leftD F b)) := by
      rcases lt_or_eq_of_le hab with hlt|e
      · exact ho a b hlt
      · subst b
        exact emptyOpen F a
    rw [afterRead,leftRead] at ho'
    exact ⟨hc a b hab,ho',hi a b hab⟩
  · intro h F
    have hh := h F.val ((lawRead F.val).mp F.property)
    refine ⟨fun a b hab => (hh a b hab).1, ?_, fun a b hab => (hh a b hab).2.2⟩
    intro a b hab
    rw [afterRead,leftRead]
    exact (hh a b hab.le).2.1

end Sub.S5487s2
