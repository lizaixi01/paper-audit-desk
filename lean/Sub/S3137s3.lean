import Audit.A3137
import Audit.A3137s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3137s3

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3137.claim_3 ↔ Audit.A3137s3.claim_1 := by
  unfold Audit.A3137.claim_3 Audit.A3137s3.claim_1
  constructor
  · intro h F K fF ffF fK ffK a m n k r hr hrn hk α B hb Code hd y c e hc hy he hu R hH C
    exact Set.ext_iff.mp (h F K m n k r hr hrn hk α B hb Code hd y c e hc hy he hu R hH) C
  · intro h F K fF ffF fK ffK a m n k r hr hrn hk α B hb Code hd y c e hc hy he hu R hH
    exact Set.ext (fun C => h F K m n k r hr hrn hk α B hb Code hd y c e hc hy he hu R hH C)

end Sub.S3137s3
