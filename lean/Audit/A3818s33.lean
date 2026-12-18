import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s33

open scoped BigOperators
abbrev Bit := ZMod 2
abbrev Site (L : ℕ) := Fin 3 → ZMod L
abbrev Cube := Fin 3 → Fin 2
abbrev PauliConfiguration (L : ℕ) := Site L → Fin 2 → Fin 2 → Bit

def ccLocation : Fin 8 → Fin 3 → ℤ :=
  ![![1,0,1],![1,1,1],![1,0,0],![1,1,0],
    ![0,1,0],![0,0,0],![0,1,1],![0,0,1]]

def ccOpposite (c : Fin 8) : Fin 8 := if c < 4 then c+4 else c-4

def ccFirstGenerator : Fin 18 → Fin 8 → ℕ := ![
  ![5,2,14,13,10,0,9,6],
  ![2,10,8,2,8,0,2,8],
  ![8,10,2,2,2,10,8,2],
  ![8,10,10,2,10,0,8,8],
  ![8,10,2,2,8,0,8,2],
  ![2,10,0,10,2,0,8,8],
  ![2,0,2,10,8,10,0,8],
  ![2,10,2,8,8,0,0,10],
  ![2,2,8,10,8,0,8,2],
  ![2,8,10,10,8,10,0,8],
  ![2,8,2,10,8,10,2,2],
  ![2,10,0,8,2,0,8,10],
  ![2,8,10,10,2,0,0,8],
  ![2,10,8,2,8,0,0,10],
  ![2,8,10,10,8,0,10,8],
  ![2,8,0,10,8,10,0,2],
  ![2,2,0,8,8,10,0,10],
  ![2,10,8,2,8,2,2,10]]

def ccSwap (w : ℕ) : ℕ := (w%4)*4+w/4

def ccSecond (code : Fin 18) (g : Bool) (c : Fin 8) : ℕ :=
  if g then
    let w := ccFirstGenerator code (ccOpposite c)
    if code = 0 then w else ccSwap (w/2)
  else ccFirstGenerator code c

def ccBit (b : Bool) : Bit := if b then 1 else 0

def ccSeed (code : Fin 18) (g : Fin 2) (v : Cube) (b q : Fin 2) : Bit :=
  ∑ i : Fin 8, if ccLocation i = fun j => ((v j : ℕ) : ℤ) then
    ccBit ((ccSecond code (g = 1) i).testBit (2*(q : ℕ)+(b : ℕ))) else 0

def ccTranslate (L : ℕ) (code : Fin 18) (g : Fin 2) (u : Site L) :
    PauliConfiguration L :=
  fun v b q => ∑ i : Cube,
    if v = u + (fun j => ((i j : ℕ) : ZMod L)) then ccSeed code g i b q else 0

def ccStabilizer (L : ℕ) (code : Fin 18) : Submodule Bit (PauliConfiguration L) :=
  Submodule.span Bit (Set.range (fun p : Fin 2 × Site L => ccTranslate L code p.1 p.2))

noncomputable def ccLogicalQubits (L : ℕ) (code : Fin 18) : ℕ :=
  2 * L^3 - Module.finrank Bit (ccStabilizer L code)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ L : ℕ, 0 < L → ∀ code : Fin 18, 2 ≤ ccLogicalQubits L code

end Audit.A3818s33
