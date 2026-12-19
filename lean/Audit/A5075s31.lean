import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s31

abbrev Grade := Set.Icc (0:ℝ) 1
abbrev Binary := Grade → Grade → Grade

def risingOp (A : Binary) : Prop :=
  (∀ x, Monotone (A x)) ∧ (∀ y, Monotone (fun x => A x y))

def unitary (U : Binary) (e : Grade) : Prop :=
  risingOp U ∧ (∀ x, U x e = x) ∧ (∀ x y, U x y = U y x) ∧
    ∀ x y z, U (U x y) z = U x (U y z)

def condLeft (F U : Binary) : Prop :=
  ∀ x y z, U y z < ⊤ → F x (U y z) = U (F x y) (F x z)

def smooth (F : Binary) := Continuous (Function.uncurry F)

-- Z_k has the boundary laws and absorption, without symmetry
-- or associativity. Section 4 imposes no strict bounds on k.
def relaxedData (F : Binary) (k : Grade) : Prop :=
  risingOp F ∧ (∀ x, x ≤ k → F ⊥ x = x) ∧ (∀ x, k ≤ x → F ⊤ x = x) ∧
    ∀ x, F k x = k ∧ F x k = k

def claim_1 : Prop :=
  ∀ (F U : Binary) (k : Grade), relaxedData F k → smooth F →
    unitary U ⊥ → smooth U → condLeft F U →
    ∀ y u v, F y (U u v) < ⊤ →
      U u v < ⊤ ∧ F y (U u v) = U (F y u) (F y v) ∧ U (F y u) (F y v) < ⊤

end Audit.A5075s31
