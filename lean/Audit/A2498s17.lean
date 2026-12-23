import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s17

abbrev Vec (m : ℕ) := Fin m → ZMod 3

abbrev Coord (m : ℕ) := {x : Vec m // x ≠ 0}

def dot {m : ℕ} (v x : Vec m) : ZMod 3 :=
  ∑ i : Fin m, v i * x i

def vecWeight {m : ℕ} (x : Vec m) : ℕ :=
  Fintype.card {i : Fin m // x i ≠ 0}

def smallSupport (m k : ℕ) : Set (Vec m) :=
  {x | x ≠ 0 ∧ vecWeight x ≤ k}

noncomputable def gfun (m k : ℕ) (x : Vec m) : ZMod 3 :=
  @ite (ZMod 3) (x ∈ smallSupport m k)
    (Classical.propDecidable (x ∈ smallSupport m k))
    1 0

noncomputable def ternaryCode (m k : ℕ) : Submodule (ZMod 3) (Coord m → ZMod 3) :=
  Submodule.span (ZMod 3)
    {w | ∃ u : ZMod 3, ∃ v : Vec m,
      w = fun x : Coord m => u * gfun m k x.1 + dot v x.1}

def wordWeight {m : ℕ} (w : Coord m → ZMod 3) : ℕ :=
  Fintype.card {x : Coord m // w x ≠ 0}

def nzWeights (m k : ℕ) : Set ℕ :=
  {d | ∃ w : Coord m → ZMod 3,
    w ∈ ternaryCode m k ∧ w ≠ 0 ∧ wordWeight w = d}

noncomputable def wMin (m k : ℕ) : ℕ := sInf (nzWeights m k)

noncomputable def wMax (m k : ℕ) : ℕ := sSup (nzWeights m k)

def codeLength (m : ℕ) : ℕ := Fintype.card (Coord m)

noncomputable def codeDim (m k : ℕ) : ℕ :=
  Module.finrank (ZMod 3) (ternaryCode m k)

def weightSum (m k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, 2 ^ j * Nat.choose m j

def threshold (m k : ℕ) : ℕ :=
  2 * (3 ^ m - 3 ^ (m - 1)) + 2 ^ (k + 1) * Nat.choose (m - 1) k - 2

def claim_1 : Prop :=
  ∀ m k : ℕ,
    5 ≤ m →
    2 ≤ k →
    k ≤ (m - 1) / 2 →
      codeLength m = 3 ^ m - 1 ∧
      codeDim m k = m + 1 ∧
      wMin m k = weightSum m k ∧
      (((wMin m k : ℚ) / (wMax m k : ℚ) ≤ (2 : ℚ) / 3) ↔
        3 * weightSum m k ≤ threshold m k)

end Audit.A2498s17
