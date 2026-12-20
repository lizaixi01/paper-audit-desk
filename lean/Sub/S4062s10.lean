import Mathlib
import Audit.A4062
import Audit.A4062s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4062s10

private theorem readChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) :
    Audit.A4062.eta x = Audit.A4062s10.quadChar x := by
  unfold Audit.A4062.eta Audit.A4062s10.quadChar
  have h : (∃ r : K, x = r*r) ↔ (∃ r : K, r*r = x) :=
    ⟨fun ⟨r,hr⟩ => ⟨r,hr.symm⟩,fun ⟨r,hr⟩ => ⟨r,hr.symm⟩⟩
  simp only [h]

private theorem readOmega {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : K) (d i : ℕ) :
    Audit.A4062.cOmega c d i = Audit.A4062s10.spectralWeight c d i := by
  unfold Audit.A4062.cOmega Audit.A4062s10.spectralWeight Audit.A4062s10.preimageCount
  congr 1 <;> ext b <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  all_goals congr 2 <;> ext x <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and]

private theorem readTrace {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) :
    Audit.A4062.aTrace c = Audit.A4062s10.pointTrace c := by
  unfold Audit.A4062.aTrace Audit.A4062s10.pointTrace
  congr 3 <;> ext pt <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4062.claim_10 ↔ Audit.A4062s10.claim_1 := by
  unfold Audit.A4062.claim_10 Audit.A4062s10.claim_1
  simp only [readChar,readOmega,readTrace,one_div_mul_eq_div] <;> rfl

end Sub.S4062s10
