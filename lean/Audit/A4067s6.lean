import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s6

open scoped Classical

/-- Primitive `q`-th root of unity `ξ = exp(2πi / q)`. -/
noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Complex-valued sequence `A_i = ξ ^ a_i` associated to a `q`-ary sequence `a`. -/
noncomputable def seqOfZMod {q L : ℕ} (a : Fin L → ZMod q) : Fin L → ℂ :=
  fun i => (xi q) ^ (a i).val

/-- Complex-valued array `C_{i,g} = ξ ^ c_{i,g}` associated to a `q`-ary array `c`. -/
noncomputable def arrOfZMod {q L1 L2 : ℕ} (c : Fin L1 → Fin L2 → ZMod q) :
    Fin L1 → Fin L2 → ℂ :=
  fun i g => (xi q) ^ (c i g).val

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

/-- Reversal index `g ↦ L2 - 1 - g`. -/
def revIdx {L : ℕ} (g : Fin L) : Fin L :=
  ⟨L - 1 - g.val, by omega⟩

/-- Corollary 1 of arXiv:2107.11599v1:
Given a binary (L1, Z1)-ZCP (a, b) and a q-ary (L2, Z2)-ZCP (c, d) (for positive even q),
define s_{i,g} = c_g - (d_{L2 - 1 - g} + c_g)(a_i ⊕ b_i) + (q/2) a_i and
t_{i,g} = d_g - (d_{L2 - 1 - g} + c_g)(a_i ⊕ b_i) + (q/2) a_i over ZMod q.
Then (s, t) is a q-ary ((L1, L2), (Z1, Z2))-ZCAP (and in particular an (L1, L2)-GCAP
when L1 = Z1 and L2 = Z2). -/
def claim_1 : Prop :=
  ∀ (q L1 Z1 L2 Z2 : ℕ), 0 < q → Even q →
    ∀ (a b : Fin L1 → ZMod 2), IsZCP 2 L1 Z1 a b →
    ∀ (c d : Fin L2 → ZMod q), IsZCP q L2 Z2 c d →
      let s : Fin L1 → Fin L2 → ZMod q := fun i g =>
        c g - (d (revIdx g) + c g) * ((a i + b i).val : ZMod q) +
          ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)
      let t : Fin L1 → Fin L2 → ZMod q := fun i g =>
        d g - (d (revIdx g) + c g) * ((a i + b i).val : ZMod q) +
          ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)
      IsZCAP q L1 L2 Z1 Z2 s t

end Audit.A4067s6
