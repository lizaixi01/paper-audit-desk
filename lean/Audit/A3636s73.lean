import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s73

open scoped BigOperators

def signedAdj {V : Type} (A : Matrix V V ℝ) : Prop :=
  (∀ v, A v v = 0) ∧ (∀ v w, A v w = A w v) ∧
  ∀ v w, A v w = 0 ∨ A v w = 1 ∨ A v w = -1
noncomputable def unsigned {V : Type} (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of (fun i j => |A i j|)
noncomputable def degree {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) := Matrix.diagonal (fun i => ∑ j, |A i j|)
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ),
    signedAdj A →
    (degree A - unsigned A)+(degree A + unsigned A) = (2:ℝ) • degree A

end Audit.A3636s73
