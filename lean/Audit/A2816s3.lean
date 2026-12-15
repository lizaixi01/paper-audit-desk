import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s3

structure ProjectiveData where
  carrier : Type
  topology : TopologicalSpace carrier
  domain : Set carrier
  frontier : Set carrier
  distance : carrier → carrier → ℝ
  properlyConvexOpen : Prop

def claim_1 : Prop :=
  ∀ (P : ProjectiveData) (x y : ℕ → P.carrier) (z : P.carrier),
    P.properlyConvexOpen →
    (∀ m, x m ∈ P.domain) →
    (∀ m, y m ∈ P.domain) →
    z ∈ P.frontier →
    letI := P.topology
    Filter.Tendsto x Filter.atTop (nhds z) →
    Filter.Tendsto (fun m => P.distance (x m) (y m)) Filter.atTop (nhds 0) →
    Filter.Tendsto y Filter.atTop (nhds z)

end Audit.A2816s3
