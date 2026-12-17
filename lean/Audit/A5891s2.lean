import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s2

def gradingSimple {F A G : Type} [Field F] [Ring A] [Algebra F A] [Group G]
    (V : G → Submodule F A) : Prop :=
  iSup V = ⊤ ∧ iSupIndep V ∧
  (∀ g h, ∀ x ∈ V g, ∀ y ∈ V h, x * y ∈ V (g*h)) ∧
  ∀ I : Submodule F A, (∀ x ∈ I, ∀ y : A, x*y ∈ I ∧ y*x ∈ I) →
    I = ⨆ g, I ⊓ V g → I = ⊥ ∨ I = ⊤

def presentation {F A G : Type} [Field F] [Ring A] [Algebra F A] [Group G]
    (V : G → Submodule F A) (H : Subgroup G) (r : ℕ) (g : Fin r → G)
    (α : H → H → Fˣ) (B : Module.Basis (H × Fin r × Fin r) F A) : Prop :=
  0 < r ∧ (∀ h, α 1 h = 1 ∧ α h 1 = 1) ∧
  (∀ h j k, α h j * α (h*j) k = α j k * α h (j*k)) ∧
  (∀ h t i j k l, B (h,i,j) * B (t,k,l) =
    if j = k then (α h t : F) • B (h*t,i,l) else 0) ∧
  ∀ d, V d = Submodule.span F
    {x | ∃ (h : H) (i j : Fin r), d = (g i)⁻¹ * (h : G) * g j ∧ x = B (h,i,j)}

def claim_1 : Prop :=
  ∀ (F A G : Type) [Field F] [CharZero F] [IsAlgClosed F] [Ring A] [Nontrivial A]
    [Algebra F A] [FiniteDimensional F A] [Group G] [Fintype G]
    (V : G → Submodule F A), gradingSimple V →
    ∀ (H : Subgroup G) (r : ℕ) (g : Fin r → G) (α : H → H → Fˣ)
      (B : Module.Basis (H × Fin r × Fin r) F A), presentation V H r g α B →
      (∀ i j, B (1,i,j) ∈ V 1) ∧ (1 : A) ∈ V 1

end Audit.A5891s2
