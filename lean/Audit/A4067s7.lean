import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s7

open scoped Classical

/-- Primitive `q`-th root of unity `ξ = exp(2πi / q)`. -/
noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Complex-valued sequence `A_i = ξ ^ a_i` associated to a `q`-ary sequence `a`. -/
noncomputable def seqOfZMod {q L : ℕ} (a : Fin L → ZMod q) : Fin L → ℂ :=
  fun i => (xi q) ^ (a i).val

/-- Complex-valued array `C_{g,i} = ξ ^ c_{g,i}` associated to a `q`-ary array `c`. -/
noncomputable def arrOfZMod {q L1 L2 : ℕ} (c : Fin L1 → Fin L2 → ZMod q) :
    Fin L1 → Fin L2 → ℂ :=
  fun g i => (xi q) ^ (c g i).val

/-- 1-D aperiodic autocorrelation function `ρ(A; u)`. -/
noncomputable def aacf1D {L : ℕ} (A : Fin L → ℂ) (u : ℤ) : ℂ :=
  ∑ i : Fin L,
    if h : 0 ≤ (i.val : ℤ) + u ∧ (i.val : ℤ) + u < (L : ℤ) then
      A ⟨((i.val : ℤ) + u).toNat, by omega⟩ * starRingEnd ℂ (A i)
    else 0

/-- A q-ary (L, Z)-ZCP (a, b). -/
def IsZCP (q L Z : ℕ) (a b : Fin L → ZMod q) : Prop :=
  Z ≤ L ∧
  aacf1D (seqOfZMod a) 0 + aacf1D (seqOfZMod b) 0 = 2 * (L : ℂ) ∧
  ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 →
    aacf1D (seqOfZMod a) u + aacf1D (seqOfZMod b) u = 0

/-- 2-D aperiodic autocorrelation function `ρ(C; u1, u2)`. -/
noncomputable def aacf2D {L1 L2 : ℕ} (C : Fin L1 → Fin L2 → ℂ) (u1 u2 : ℤ) : ℂ :=
  ∑ g : Fin L1, ∑ i : Fin L2,
    if h1 : 0 ≤ (g.val : ℤ) + u1 ∧ (g.val : ℤ) + u1 < (L1 : ℤ) then
      if h2 : 0 ≤ (i.val : ℤ) + u2 ∧ (i.val : ℤ) + u2 < (L2 : ℤ) then
        C ⟨((g.val : ℤ) + u1).toNat, by omega⟩ ⟨((i.val : ℤ) + u2).toNat, by omega⟩ *
          starRingEnd ℂ (C g i)
      else 0
    else 0

/-- A q-ary ((L1, L2), (Z1, Z2))-ZCAP (s, t). -/
def IsZCAP (q L1 L2 Z1 Z2 : ℕ) (s t : Fin L1 → Fin L2 → ZMod q) : Prop :=
  Z1 ≤ L1 ∧ Z2 ≤ L2 ∧
  aacf2D (arrOfZMod s) 0 0 + aacf2D (arrOfZMod t) 0 0 = 2 * (L1 : ℂ) * (L2 : ℂ) ∧
  ∀ u1 u2 : ℤ, |u1| < (Z1 : ℤ) → |u2| < (Z2 : ℤ) → (u1, u2) ≠ (0, 0) →
    aacf2D (arrOfZMod s) u1 u2 + aacf2D (arrOfZMod t) u1 u2 = 0

/-- MSB-first `k`-th bit (0-indexed, corresponding to `i_{k+1}`) in the `m`-bit binary expansion of `x`. -/
def msbBit (m : ℕ) (x : ℕ) (k : Fin m) : ℕ :=
  (x / 2 ^ (m - 1 - k.val)) % 2

/-- Length `L_1 = 2 ^ (m - 1) + ∑_{α = t' + 1}^{m - 1} d_α 2 ^ (α - 1) + 2 ^ v`. -/
def lenZCP (m t' v : ℕ) (dCoeff : ℕ → ZMod 2) : ℕ :=
  2 ^ (m - 1) +
    (Finset.Icc (t' + 1) (m - 1)).sum (fun α => (dCoeff α).val * 2 ^ (α - 1)) +
    2 ^ v

/-- Lemma 5 of arXiv:2107.11599v1:
Suppose (c, d) is a q-ary GDJ pair of length 2 ^ n and (a, b) is a binary
(2 ^ (m - 1) + ∑_{α = t' + 1}^{m - 1} d_α 2 ^ (α - 1) + 2 ^ v, 2 ^ (t' - 1) + 2 ^ v)-ZCP
with v < t' < m, defined by generalized Boolean functions with permutations π1, π2,
binary coefficients p_k, p0, and q-ary coefficients v_l, v0.
Then the 2 ^ n × L_1 array pair (s, t) defined by the displayed formulas of Lemma 5
is a q-ary ((2 ^ n, L_1), (2 ^ n, 2 ^ (t' - 1) + 2 ^ v))-ZCAP. -/
def claim_1 : Prop :=
  ∀ (q n m t' v : ℕ), 0 < q → Even q → (hn : 1 ≤ n) → (hvt : v < t') → (htm : t' < m) →
    ∀ (dCoeff : ℕ → ZMod 2)
      (π1 : Equiv.Perm (Fin m)) (π2 : Equiv.Perm (Fin n))
      (p : Fin m → ZMod 2) (p0 : ZMod 2)
      (vCoeff : Fin n → ZMod q) (v0 : ZMod q),
      let L1 := lenZCP m t' v dCoeff
      let Z1 := 2 ^ (t' - 1) + 2 ^ v
      let a : Fin L1 → ZMod 2 := fun i =>
        ((Finset.range (t' - 1)).sum (fun k =>
          if hk : k + 1 < m then
            msbBit m i.val (π1 ⟨k, by omega⟩) * msbBit m i.val (π1 ⟨k + 1, hk⟩)
          else 0) : ZMod 2) +
        (∑ k : Fin m, p k * (msbBit m i.val k : ZMod 2)) + p0
      let b : Fin L1 → ZMod 2 := fun i =>
        a i + (msbBit m i.val (π1 ⟨0, by omega⟩) : ZMod 2)
      IsZCP 2 L1 Z1 a b →
        let qHalf : ZMod q := ((q / 2 : ℕ) : ZMod q)
        let s : Fin (2 ^ n) → Fin L1 → ZMod q := fun g i =>
          let ib1 : ZMod q := (msbBit m i.val (π1 ⟨0, by omega⟩) : ZMod q)
          let quadG : ZMod q :=
            qHalf * ((Finset.range (n - 1)).sum (fun l =>
              if hl : l + 1 < n then
                (msbBit n g.val (π2 ⟨l, by omega⟩) : ZMod q) *
                  (msbBit n g.val (π2 ⟨l + 1, hl⟩) : ZMod q)
              else 0))
          let linG : ZMod q :=
            ∑ l : Fin n, (1 - 2 * ib1) * vCoeff l * (msbBit n g.val l : ZMod q)
          let crossTerm : ZMod q :=
            qHalf * (msbBit n g.val (π2 ⟨n - 1, by omega⟩) : ZMod q) * ib1
          let quadI : ZMod q :=
            qHalf * ((Finset.range (t' - 1)).sum (fun k =>
              if hk : k + 1 < m then
                (msbBit m i.val (π1 ⟨k, by omega⟩) : ZMod q) *
                  (msbBit m i.val (π1 ⟨k + 1, hk⟩) : ZMod q)
              else 0))
          let shiftTerm : ZMod q :=
            (qHalf * (n : ZMod q) - 2 * v0 - ∑ l : Fin n, vCoeff l) * ib1
          let linI : ZMod q :=
            (∑ k : Fin m, qHalf * ((p k).val : ZMod q) * (msbBit m i.val k : ZMod q)) +
              qHalf * (p0.val : ZMod q)
          quadG + linG + crossTerm + quadI + shiftTerm + linI
        let t : Fin (2 ^ n) → Fin L1 → ZMod q := fun g i =>
          s g i + qHalf * (msbBit n g.val (π2 ⟨0, by omega⟩) : ZMod q)
        IsZCAP q (2 ^ n) L1 (2 ^ n) Z1 s t

end Audit.A4067s7
