import Mathlib
import Audit.A5487
import Audit.A5487s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8498

open Audit.A5487
open Set Filter Topology
open scoped ENNReal
open Audit.A5487s2 (distLaw inverse)

theorem dist (f : ℝ≥0∞ → U) : DCond f ↔ distLaw f := by
  constructor
  · rintro ⟨u,a,b,g⟩
    exact ⟨a,b,u,fun i h => g i h.1 h.2⟩
  rintro ⟨a,b,u,g⟩
  exact ⟨u,a,b,fun i p q => g i ⟨p,q⟩⟩

theorem rightEnd (f : Ddf) (a) : sInf (f '' Ioi a) = afterD f a := by
  apply le_antisymm
  · exact le_iInf fun i => le_iInf fun h => sInf_le ⟨i,h,rfl⟩
  exact le_sInf (by rintro _ ⟨i,u,rfl⟩;exact iInf₂_le i (mem_Ioi.mp u))

theorem leftEnd (f : Ddf) (b) : sSup (f '' Iio b) = leftD f b := by
  apply le_antisymm
  · exact sSup_le (by rintro _ ⟨i,u,rfl⟩;exact le_iSup₂_of_le i (mem_Iio.mp u) le_rfl)
  exact iSup_le fun i => iSup_le fun h => le_sSup ⟨i,h,rfl⟩

theorem solution : Audit.A5487.claim_2 ↔ Audit.A5487s2.claim_1 := by
  constructor
  · intro h f d a b p
    let F : Ddf := ⟨f,(dist f).mpr d⟩
    obtain ⟨w,y,z⟩ := h F
    refine ⟨w a b p,?_,z a b p⟩
    change ContinuousOn F (Ioo a b) ↔ StrictMonoOn (Q F) (Ioo (sInf (F '' Ioi a)) (sSup (F '' Iio b)))
    rw [rightEnd,leftEnd]
    rcases p.eq_or_lt with rfl|q
    · have e : leftD F a ≤ afterD F a := by
        exact iSup_le fun i => iSup_le fun v => le_iInf fun j =>
          le_iInf fun t => F.mono (v.trans t).le
      rw [Ioo_eq_empty_of_le e,Ioo_self]
      exact iff_of_true (continuousOn_empty _) (by intro _ h;exact h.elim)
    exact y _ _ q
  intro h F
  have g := h F ((dist F).mp F.property)
  refine ⟨fun a b e => (g a b e).1,?_,fun a b e => (g a b e).2.2⟩
  intro a b e
  rw [←rightEnd,←leftEnd]
  exact (g a b e.le).2.1

end Sub.S8498
