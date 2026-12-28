import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s9

def coordD {m : ℕ} (V : Set (Fin m → Fin 2)) : Set (Fin m) :=
  {i | ∃ u ∈ V, ∃ w ∈ V, u i ≠ w i}

def flipBit (x : Fin 2) : Fin 2 :=
  if x = 0 then 1 else 0

def flipAt {m : ℕ} (x : Fin m → Fin 2) (i : Fin m) : Fin m → Fin 2 :=
  fun j => if j = i then flipBit (x i) else x j

def cubeHull {m : ℕ} (V : Set (Fin m → Fin 2)) : Set (Fin m → Fin 2) :=
  {x | ∀ u ∈ V, ∀ i : Fin m, i ∉ coordD V → x i = u i}

def claim_1 : Prop :=
  ∀ (m : ℕ) (V : Set (Fin m → Fin 2)) (v : Fin m → Fin 2) (i : Fin m),
    v ∈ V →
    i ∈ coordD V →
    flipAt v i ∈ cubeHull V ∧
      flipAt v i i ≠ v i ∧
      (∀ j : Fin m, j ≠ i → flipAt v i j = v j)

end Audit.A3500s9
