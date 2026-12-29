import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s67

def mnist_depth_grid : Finset ℕ :=
  {3, 5, 8, 10, 14, 20, 28, 36, 44, 54, 64, 74, 84, 94, 100}

def claim_1 : Prop :=
  mnist_depth_grid.card = 15

end Audit.A10265s67
