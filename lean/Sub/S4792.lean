import Audit.A4458
import Audit.A4458s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4792

open Finset

theorem sameAverage {n : ℕ} (y : Fin n → ℝ) (k : Fin (n+1)) :
    Audit.A4458.esymmMean n y k.val = Audit.A4458s1.symAvg y k := by
  have e : (univ.filter (fun s : Finset (Fin n) => s.card = k.val)) =
      powersetCard k.val (univ : Finset (Fin n)) := by
    ext a
    simp [mem_powersetCard]
  unfold Audit.A4458.esymmMean Audit.A4458s1.symAvg
  rw [e,div_eq_mul_inv,mul_comm]

theorem sameTuples {n : ℕ} (s : Fin (n+1) → ℝ) :
    Audit.A4458.attainable n s ↔ Audit.A4458s1.attainableTuple s := by
  unfold Audit.A4458.attainable Audit.A4458s1.attainableTuple
  exact exists_congr (fun y => forall_congr' (fun k => by rw [sameAverage y k]))

theorem solution : Audit.A4458.claim_1 ↔ Audit.A4458s1.claim_1 := by
  constructor
  · intro h n s a t
    exact (sameTuples _).mp (h n s ((sameTuples s).mpr a) t)
  · intro h n s a t
    exact (sameTuples _).mpr (h n s ((sameTuples s).mp a) t)

end Sub.S4792
