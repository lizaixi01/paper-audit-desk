import Mathlib
import Audit.A3132
import Audit.A3132s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s17

set_option maxHeartbeats 100000 in
theorem zfactor_eq (k n : ℕ) (p : Nat.Partition n) : (Audit.A3132.Zpow k n p : ℚ) = Audit.A3132s17.zFactor k p := by
  unfold Audit.A3132.Zpow Audit.A3132s17.zFactor
  have hfilter : (Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => Audit.A3132.permPartition (γ^k) = p)) =
      Finset.univ.filter (fun γ : Equiv.Perm (Fin n) => Audit.A3132s17.paperCycleType (γ^k) = p.parts) := by
    apply Finset.filter_congr
    intro γ _
    have hparts : (Audit.A3132.permPartition (γ^k)).parts = Audit.A3132s17.paperCycleType (γ^k) := by
      unfold Audit.A3132.permPartition Audit.A3132s17.paperCycleType
      rw [Equiv.Perm.sum_cycleType]
    rw [← hparts]
    exact ⟨congrArg Nat.Partition.parts,Nat.Partition.ext⟩
  rw [hfilter, ← Finset.sum_boole]

set_option maxHeartbeats 100000 in
theorem symfactor_eq (n : ℕ) (p : Nat.Partition n) : (Audit.A3132.symP n p : ℚ) = Audit.A3132s17.symFactor p := by
  unfold Audit.A3132.symP Audit.A3132s17.symFactor
  rw [Nat.cast_prod]
  symm
  refine Finset.prod_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ he
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

set_option maxHeartbeats 100000 in
theorem delta_eq {n : ℕ} (g : Equiv.Perm (Fin n)) : Audit.A3132.gDelta g = Audit.A3132s17.gdelta g := rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3132.claim_17 ↔ Audit.A3132s17.claim_1 := by
  unfold Audit.A3132.claim_17 Audit.A3132s17.claim_1
  simp only [zfactor_eq,symfactor_eq,delta_eq,pow_two]

end Sub.S3132s17
