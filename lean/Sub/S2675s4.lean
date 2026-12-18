import Audit.A2675
import Audit.A2675s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2675s4

theorem minor_eq (f : Fin 4 → ℝ → ℝ) (s t : ℝ) :
    (Matrix.of ![![iteratedDeriv 3 (f 2) s,iteratedDeriv 3 (f 3) s],
      ![iteratedDeriv 4 (f 2) t,iteratedDeriv 4 (f 3) t]]).det =
        Audit.A2675s4.minorValue f s t :=
  Matrix.det_fin_two _

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2675.claim_4 ↔ Audit.A2675s4.claim_1 := by
  unfold Audit.A2675.claim_4 Audit.A2675s4.claim_1 Audit.A2675s4.printedBound
  constructor
  · intro h f hf
    constructor
    · rintro ⟨ha,hb,hc⟩
      obtain ⟨ha',c,hcpos,hb',hc'⟩ := (h f hf).mp ⟨hb,ha,hc⟩
      refine ⟨ha',c,hcpos,hb',?_⟩
      intro s hs t ht
      rw [← minor_eq f s t]
      exact hc' s hs t ht
    · rintro ⟨ha,c,hcpos,hb,hc⟩
      have hr := (h f hf).mpr ⟨ha,c,hcpos,hb,fun s hs t ht =>
        (minor_eq f s t).symm ▸ hc s hs t ht⟩
      exact ⟨hr.2.1,hr.1,hr.2.2⟩
  · intro h f hf
    constructor
    · rintro ⟨ha,hb,hc⟩
      obtain ⟨hb',c,hpc,hd,he⟩ := (h f hf).mp ⟨hb,ha,hc⟩
      refine ⟨hb',c,hpc,hd,?_⟩
      intro s hs t ht
      rw [minor_eq f s t]
      exact he s hs t ht
    · rintro ⟨ha,c,hpc,hb,hc⟩
      have hr := (h f hf).mpr ⟨ha,c,hpc,hb,fun s hs t ht =>
        minor_eq f s t ▸ hc s hs t ht⟩
      exact ⟨hr.2.1,hr.1,hr.2.2⟩

end Sub.S2675s4
