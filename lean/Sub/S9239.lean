import Mathlib
import Audit.A7667

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9239

open MeasureTheory Set
open Audit.A7667

theorem prove_claim_6 : Audit.A7667.claim_6 := by
  intro d D C T _ hel μ hμ ν hν p hp0 hp1 hblend t htμ htν
  obtain ⟨hfunc, S, -, hstrict⟩ := hel
  obtain ⟨hne, -⟩ := hfunc (blend p μ ν) hblend
  obtain ⟨s, hs⟩ := hne
  have hrisk : ∀ x : D, risk S (blend p μ ν) x
      = ENNReal.ofReal (1 - p) * risk S μ x + ENNReal.ofReal p * risk S ν x := by
    intro x
    unfold risk blend
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [smul_eq_mul]
  have hle : risk S (blend p μ ν) t ≤ risk S (blend p μ ν) s := by
    rw [hrisk t, hrisk s]
    gcongr
    · exact hstrict.1 μ hμ t htμ s (mem_univ s)
    · exact hstrict.1 ν hν t htν s (mem_univ s)
  have hge : risk S (blend p μ ν) s ≤ risk S (blend p μ ν) t :=
    hstrict.1 (blend p μ ν) hblend s hs t (mem_univ t)
  exact hstrict.2 (blend p μ ν) hblend s hs t (mem_univ t) (le_antisymm hge hle)

end Sub.S9239
