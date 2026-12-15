import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s16

noncomputable def hammingWeight {m : ℕ} (x : Fin m → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

def supportSet (m k : ℕ) : Set (Fin m → ZMod 3) :=
  {x | x ≠ 0 ∧ hammingWeight x ≤ k}

noncomputable def gfun (m k : ℕ) : (Fin m → ZMod 3) → ZMod 3 :=
  (supportSet m k).indicator (fun _ => 1)

noncomputable def codeCf (m : ℕ) (f : (Fin m → ZMod 3) → ZMod 3) :
    Set ({x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3) :=
  {c | ∃ u : ZMod 3, ∃ v : Fin m → ZMod 3,
    c = fun x => u * f x.val + ∑ i : Fin m, v i * x.val i}

noncomputable def codewordWeight {m : ℕ}
    (c : {x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun x => c x ≠ 0)).card

noncomputable def nonzeroWeightSet (m : ℕ) (f : (Fin m → ZMod 3) → ZMod 3) : Set ℕ :=
  {w | ∃ c ∈ codeCf m f, codewordWeight c = w ∧ w ≠ 0}

def claim_1 : Prop :=
  (nonzeroWeightSet 7 (gfun 7 2)).ncard = 5 ∧
  (nonzeroWeightSet 7 (gfun 7 2)).ncard ≠ 7

end Audit.A2498s16
