import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5075s6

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

abbrev Fuzzy := Grade → Grade

noncomputable def extend (A : Binary) (f g : Fuzzy) (z : Grade) :=
  sSup {t : Grade | ∃ x y, A x y = z ∧ t = min (f x) (g y)}

def isConvexF (f : Fuzzy) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y

def distribution (F U : Binary) : Prop :=
  ∀ f : Fuzzy, isConvexF f → ∀ (g h : Fuzzy) (z : Grade),
    extend F f (extend U g h) z = extend U (extend F f g) (extend F f h) z

def claim_1 : Prop :=
  ∀ (F S : Binary) (k : Grade), relaxedData F k → smooth F →
    unitary S ⊥ → smooth S → condLeft F S → distribution F S

end Audit.A5075s6
