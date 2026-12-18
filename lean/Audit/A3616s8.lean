import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3616s8

def rowSpace {R G : Type} [CommRing R] [Group G]
    (v : MonoidAlgebra R G) : Submodule R (G → R) :=
  Submodule.span R (Set.range fun a : G => fun b : G => v.coeff (a⁻¹ * b))

def permute {R G : Type} [CommRing R] (e : Equiv.Perm G) : (G → R) →ₗ[R] (G → R) where
  toFun x b := x (e b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [Fintype R] [Module.Injective R R]
    (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (v : MonoidAlgebra R G) (g h : G),
    ∃ e : Equiv.Perm G, Submodule.map (permute e) (rowSpace v) =
      rowSpace (MonoidAlgebra.single (g*h) (v.coeff g))

end Audit.A3616s8
