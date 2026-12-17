import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s9

open scoped Classical

/-- Primitive `q`-th root of unity `ξ = exp(2πi / q)`. -/
noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Complex-valued array `C_{i,g} = ξ ^ c_{i,g}` associated to a `q`-ary array `c`. -/
noncomputable def arrOfZMod {q L1 L2 : ℕ} (c : Fin L1 → Fin L2 → ZMod q) :
    Fin L1 → Fin L2 → ℂ :=
  fun i g => (xi q) ^ (c i g).val

/-- 2-D aperiodic autocorrelation function `ρ(C; u1, u2)`. -/
noncomputable def aacf2D {L1 L2 : ℕ} (C : Fin L1 → Fin L2 → ℂ) (u1 u2 : ℤ) : ℂ :=
  ∑ i : Fin L1, ∑ g : Fin L2,
    if h1 : 0 ≤ (i.val : ℤ) + u1 ∧ (i.val : ℤ) + u1 < (L1 : ℤ) then
      if h2 : 0 ≤ (g.val : ℤ) + u2 ∧ (g.val : ℤ) + u2 < (L2 : ℤ) then
        C ⟨((i.val : ℤ) + u1).toNat, by omega⟩ ⟨((g.val : ℤ) + u2).toNat, by omega⟩ *
          starRingEnd ℂ (C i g)
      else 0
    else 0

/-- A q-ary ((L1, L2), (Z1, Z2))-ZCAP (s, t). -/
def IsZCAP (q L1 L2 Z1 Z2 : ℕ) (s t : Fin L1 → Fin L2 → ZMod q) : Prop :=
  Z1 ≤ L1 ∧ Z2 ≤ L2 ∧
  aacf2D (arrOfZMod s) 0 0 + aacf2D (arrOfZMod t) 0 0 = 2 * (L1 : ℂ) * (L2 : ℂ) ∧
  ∀ u1 u2 : ℤ, |u1| < (Z1 : ℤ) → |u2| < (Z2 : ℤ) → (u1, u2) ≠ (0, 0) →
    aacf2D (arrOfZMod s) u1 u2 + aacf2D (arrOfZMod t) u1 u2 = 0

/-- MSB-first `k`-th bit (0-indexed) in the `w`-bit binary expansion of `x`. -/
def msbBit (w : ℕ) (x : ℕ) (k : Fin w) : ℕ :=
  (x / 2 ^ (w - 1 - k.val)) % 2

/-- First binary Boolean polynomial `a(x1, x2, x3, x4)` from Lemma 6 / Theorem 2. -/
def polyA (x1 x2 x3 x4 : ZMod 2) : ZMod 2 :=
  x1 + x2 + x1 * x2 + x1 * x3 + x2 * x4 + x1 * x2 * x4

/-- XOR binary Boolean polynomial `a(x) ⊕ b(x)` from Lemma 6 / Theorem 2. -/
def polyAB (x1 x2 x3 x4 : ZMod 2) : ZMod 2 :=
  x1 + x4 + x1 * x2 + x2 * x3 + x2 * x4 + x3 * x4 + x1 * x4 + x1 * x2 * x3 + x1 * x3 * x4

/-- Theorem 2 of arXiv:2107.11599v1:
For positive even q, 1 ≤ m, 0 ≤ n ≤ m, a permutation π of {1, ..., m}, and
v_0, v_1, ..., v_m ∈ ZMod q, the truncated L1 × L2 array pair (s, t) = (f, f + (q/2) y_{π(1)})
with L1 = 14 * 2 ^ n, L2 = 2 ^ (m - n), Z1 = 12 * 2 ^ n, Z2 = 2 ^ (m - n)
associated to the 2-D generalized Boolean function f(x_1, x_2, x_3, x_4, y_1, ..., y_m)
is a q-ary ((L1, L2), (Z1, Z2))-ZCAP. -/
def claim_1 : Prop :=
  ∀ (q m n : ℕ), 0 < q → Even q → (hm : 1 ≤ m) → n ≤ m →
    ∀ (π : Equiv.Perm (Fin m)) (v : Fin m → ZMod q) (v0 : ZMod q),
      let L1 := 14 * 2 ^ n
      let L2 := 2 ^ (m - n)
      let Z1 := 12 * 2 ^ n
      let Z2 := 2 ^ (m - n)
      let qHalf : ZMod q := ((q / 2 : ℕ) : ZMod q)
      let s : Fin L1 → Fin L2 → ZMod q := fun i g =>
        let xVal := i.val / 2 ^ n
        let x1 : ZMod 2 := (msbBit 4 xVal ⟨0, by omega⟩ : ZMod 2)
        let x2 : ZMod 2 := (msbBit 4 xVal ⟨1, by omega⟩ : ZMod 2)
        let x3 : ZMod 2 := (msbBit 4 xVal ⟨2, by omega⟩ : ZMod 2)
        let x4 : ZMod 2 := (msbBit 4 xVal ⟨3, by omega⟩ : ZMod 2)
        let yVal := (i.val % 2 ^ n) * 2 ^ (m - n) + g.val
        let yBit : Fin m → ZMod q := fun l => (msbBit m yVal l : ZMod q)
        let quadY : ZMod q :=
          qHalf * ((Finset.range (m - 1)).sum (fun l =>
            if hl : l + 1 < m then
              yBit (π ⟨l, by omega⟩) * yBit (π ⟨l + 1, hl⟩)
            else 0))
        let linY : ZMod q := ∑ l : Fin m, v l * yBit l
        let termX : ZMod q := qHalf * ((polyA x1 x2 x3 x4).val : ZMod q)
        let coeffAB : ZMod q :=
          qHalf * (m : ZMod q) + qHalf * yBit (π ⟨m - 1, by omega⟩) -
            2 * linY - (∑ l : Fin m, v l) - 2 * v0
        quadY + linY + v0 + termX + coeffAB * ((polyAB x1 x2 x3 x4).val : ZMod q)
      let t : Fin L1 → Fin L2 → ZMod q := fun i g =>
        let yVal := (i.val % 2 ^ n) * 2 ^ (m - n) + g.val
        s i g + qHalf * (msbBit m yVal (π ⟨0, by omega⟩) : ZMod q)
      IsZCAP q L1 L2 Z1 Z2 s t

end Audit.A4067s9
