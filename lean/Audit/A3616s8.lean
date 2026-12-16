import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3616s8

def IsFrobeniusRing (R : Type) [CommRing R] : Prop :=
  Module.Injective R R

def sigmaMatrix {R : Type} {G : Type} [CommRing R] [Group G]
    (α : G → R) : Matrix G G R :=
  fun a b => α (a⁻¹ * b)

def codeOf {R : Type} {G : Type} [CommRing R] [Group G]
    (α : G → R) : Submodule R (G → R) :=
  Submodule.span R (Set.range fun a : G => sigmaMatrix α a)

def EquivalentCodes {R : Type} {G : Type} [CommRing R] [Group G]
    (C D : Submodule R (G → R)) : Prop :=
  ∃ e : Equiv.Perm G,
    (∀ x : G → R, x ∈ C → (fun b : G => x (e b)) ∈ D) ∧
    (∀ y : G → R, y ∈ D → (fun b : G => y (e.symm b)) ∈ C)

noncomputable def groupRingElem {R : Type} {G : Type} [CommRing R] [Group G] [Fintype G]
    (α : G → R) : MonoidAlgebra R G :=
  ∑ g : G, α g • MonoidAlgebra.of R G g

noncomputable def shiftedGroupRingElem {R : Type} {G : Type} [CommRing R] [Group G] [Fintype G]
    (α : G → R) (h : G) : MonoidAlgebra R G :=
  ∑ g : G, α g • MonoidAlgebra.of R G (g * h)

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [Finite R], IsFrobeniusRing R →
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), Fintype.card G = n →
  ∀ (α : G → R) (h : G) (v w : MonoidAlgebra R G),
    v = groupRingElem α →
    w = shiftedGroupRingElem α h →
    EquivalentCodes (codeOf α) (codeOf (fun t : G => α (t * h⁻¹)))

end Audit.A3616s8
