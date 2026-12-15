import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s13

noncomputable def p : Polynomial (ZMod 4) :=
  Polynomial.C 1 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 +
  Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 5 +
  Polynomial.C 3 * Polynomial.X ^ 6 + Polynomial.C 3 * Polynomial.X ^ 8 +
  Polynomial.C 1 * Polynomial.X ^ 9 + Polynomial.C 1 * Polynomial.X ^ 10

noncomputable def gen (v : Fin 16 → ZMod 4) (i : Nat) : Fin 16 → ZMod 4 :=
  fun j => v ⟨(j.val + i) % 16, Nat.mod_lt _ (by omega)⟩

noncomputable def base : Fin 16 → ZMod 4 :=
  fun j => if j.val = 0 then 1
           else if j.val ≤ 15 then p.coeff (j.val - 1)
           else 0

noncomputable def S3 : Set (Fin 16 → ZMod 4) :=
  Set.range (fun i : Fin 5 => gen base i.val)

noncomputable def C : Submodule (ZMod 4) (Fin 16 → ZMod 4) :=
  Submodule.span (ZMod 4) S3

noncomputable def leeWt (a : ZMod 4) : Nat :=
  if a = 0 then 0
  else if a = 1 ∨ a = 3 then 1
  else 2

noncomputable def vectLeeWt (v : Fin 16 → ZMod 4) : Nat :=
  ∑ i, leeWt (v i)

noncomputable def minLeeDist : Prop :=
  (∀ v : Fin 16 → ZMod 4, v ∈ C → vectLeeWt v ≠ 0 → vectLeeWt v ≥ 12) ∧
  (∃ v : Fin 16 → ZMod 4, v ∈ C ∧ vectLeeWt v = 12)

noncomputable def gray : ZMod 4 → Bool × Bool :=
  fun a => if a = 0 then (false, false)
           else if a = 1 then (false, true)
           else if a = 2 then (true, true)
           else (true, false)

noncomputable def grayVec (v : Fin 16 → ZMod 4) : Fin 32 → Bool :=
  fun j => if j.val % 2 = 0 then (gray (v ⟨j.val / 2, by omega⟩)).1
           else (gray (v ⟨j.val / 2, by omega⟩)).2

noncomputable def grayC : Set (Fin 32 → Bool) := Set.image grayVec C

noncomputable def hamDist (v w : Fin 32 → Bool) : Nat :=
  ∑ i, if v i ≠ w i then 1 else 0

noncomputable def minHamDist : Prop :=
  (∀ v w : Fin 32 → Bool, v ∈ grayC → w ∈ grayC → v ≠ w → hamDist v w ≥ 12) ∧
  (∃ v w : Fin 32 → Bool, v ∈ grayC ∧ w ∈ grayC ∧ v ≠ w ∧ hamDist v w = 12)

noncomputable def weightCount (w : Nat) : Nat :=
  Nat.card {v : Fin 16 → ZMod 4 // v ∈ C ∧ vectLeeWt v = w}

noncomputable def claim_1 : Prop :=
  Nat.card C = 4 ^ 5 ∧
  minLeeDist ∧
  Nat.card grayC = 2 ^ 10 ∧
  minHamDist ∧
  weightCount 0 = 1 ∧
  weightCount 12 = 240 ∧
  weightCount 16 = 542 ∧
  weightCount 20 = 240 ∧
  weightCount 32 = 1 ∧
  (∀ w : Nat, w ≠ 0 → w ≠ 12 → w ≠ 16 → w ≠ 20 → w ≠ 32 → weightCount w = 0)

end Audit.A2504s13
