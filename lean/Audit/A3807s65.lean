import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s65

def GF4elem : Type := Fin 4

def gf4Zero : GF4elem := ⟨0, by decide⟩
def gf4One : GF4elem := ⟨1, by decide⟩
def gf4Omega : GF4elem := ⟨2, by decide⟩
def gf4OmegaBar : GF4elem := ⟨3, by decide⟩

def gf4Mul (x y : GF4elem) : GF4elem :=
  ⟨(x.1 * y.1) % 4, by omega⟩

def gf4Add (x y : GF4elem) : GF4elem :=
  ⟨(x.1 + y.1) % 4, by omega⟩

def gf4Trace (x : GF4elem) : GF4elem :=
  x

def GF4Vector (n : ℕ) := Fin n → GF4elem

def gf4VectorAdd (n : ℕ) (u v : GF4Vector n) : GF4Vector n :=
  fun i => gf4Add (u i) (v i)

def gf4VectorScale (n : ℕ) (a : GF4elem) (u : GF4Vector n) : GF4Vector n :=
  fun i => gf4Mul a (u i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (u : GF4Vector n),
    gf4VectorAdd n
      (gf4VectorScale n gf4Omega
        (fun i => gf4Trace (gf4Mul gf4Omega (u i))))
      (gf4VectorScale n gf4OmegaBar
        (fun i => gf4Trace (gf4Mul gf4OmegaBar (u i)))) = u

end Audit.A3807s65
