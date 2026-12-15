import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s27

def gramMatrix {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) : Matrix ι ι ℝ :=
  fun i j => @inner ℝ E _ (v i) (v j)

def claim_1 : Prop :=
  ∀ {ι : Type*} [DecidableEq ι] [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E),
    Matrix.PosSemidef (gramMatrix v) ∧
    ((gramMatrix v).det ≠ 0 ↔ LinearIndependent ℝ v)

end Audit.A3914s27
