import Mathlib
import Audit.A1790

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7696

open Audit.A1790

theorem row35 : partitionRow 35 = [1, 2, 4, 8, 14, 24, 40, 64, 100, 154, 232, 344, 504, 728, 1040, 1472, 2062, 2864, 3948, 5400, 7336, 9904, 13288, 17728, 23528, 31066, 40824, 53408, 69568, 90248, 116624, 150144, 192612, 246256, 313808, 398640] := by
  decide +kernel

theorem prove_claim_1 : Audit.A1790.claim_1 := by
  unfold claim_1 paperInequality
  rw [row35]
  decide +kernel

end Sub.S7696
