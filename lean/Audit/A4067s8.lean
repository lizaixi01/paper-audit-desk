import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s8

open scoped BigOperators

/-- Primitive q-th root of unity ξ = exp(2πi / q). -/
noncomputable def xiRoot (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- 2-D aperiodic autocorrelation function ρ(A; u₁, u₂) of an L₁ × L₂ complex array A. -/
noncomputable def aacf2D {L₁ L₂ : ℕ} (A : Fin L₁ → Fin L₂ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  ∑ i : Fin L₁, ∑ g : Fin L₂,
    if h1 : 0 ≤ (i : ℤ) + u₁ ∧ (i : ℤ) + u₁ < (L₁ : ℤ) then
      if h2 : 0 ≤ (g : ℤ) + u₂ ∧ (g : ℤ) + u₂ < (L₂ : ℤ) then
        A ⟨((i : ℤ) + u₁).toNat, by omega⟩ ⟨((g : ℤ) + u₂).toNat, by omega⟩ * star (A i g)
      else 0
    else 0

/-- A pair of L₁ × L₂ complex arrays (S, T) is an ((L₁, L₂), (Z₁, Z₂))-ZCAP. -/
def IsZCAP {L₁ L₂ : ℕ} (Z₁ Z₂ : ℕ) (S T : Fin L₁ → Fin L₂ → ℂ) : Prop :=
  aacf2D S 0 0 + aacf2D T 0 0 = 2 * (L₁ : ℂ) * (L₂ : ℂ) ∧
  ∀ u₁ u₂ : ℤ, |u₁| < (Z₁ : ℤ) → |u₂| < (Z₂ : ℤ) → (u₁ ≠ 0 ∨ u₂ ≠ 0) →
    aacf2D S u₁ u₂ + aacf2D T u₁ u₂ = 0

/-- MSB-first binary digit (l + 1)-th bit (0-indexed l : Fin m) of integer g < 2^m in ZMod q. -/
def binDigit (q m : ℕ) (g : Fin (2 ^ m)) (l : Fin m) : ZMod q :=
  (((g.val / 2 ^ (m - 1 - l.val)) % 2 : ℕ) : ZMod q)

/-- The array entry s_{i, g} ∈ ZMod q of Lemma 6 in arXiv:2107.11599v1. -/
def lemma6S (q m : ℕ) (hm : 0 < m) (π : Equiv.Perm (Fin m))
    (v₀ : ZMod q) (v : Fin m → ZMod q) (i : Fin 14) (g : Fin (2 ^ m)) : ZMod q :=
  let qHalf : ZMod q := ((q / 2 : ℕ) : ZMod q)
  let i₁ : ZMod q := (((i.val / 8) % 2 : ℕ) : ZMod q)
  let i₂ : ZMod q := (((i.val / 4) % 2 : ℕ) : ZMod q)
  let i₃ : ZMod q := (((i.val / 2) % 2 : ℕ) : ZMod q)
  let i₄ : ZMod q := ((i.val % 2 : ℕ) : ZMod q)
  let gbit : Fin m → ZMod q := binDigit q m g
  let quad : ZMod q :=
    ∑ l : Fin (m - 1), gbit (π ⟨l.val, by omega⟩) * gbit (π ⟨l.val + 1, by omega⟩)
  let lin : ZMod q := ∑ l : Fin m, v l * gbit l
  let sumV : ZMod q := ∑ l : Fin m, v l
  let polyA : ZMod q := i₁ + i₂ + i₁ * i₂ + i₁ * i₃ + i₂ * i₄ + i₁ * i₂ * i₄
  let polyAB : ZMod q :=
    i₁ + i₄ + i₁ * i₂ + i₂ * i₃ + i₂ * i₄ + i₃ * i₄ + i₁ * i₄ + i₁ * i₂ * i₃ + i₁ * i₃ * i₄
  qHalf * quad + lin + v₀ + qHalf * polyA +
    (qHalf * gbit (π ⟨m - 1, by omega⟩) + qHalf * (m : ZMod q) - 2 * lin - sumV - 2 * v₀) * polyAB

/-- The array entry t_{i, g} = s_{i, g} + (q/2) g_{π(1)} ∈ ZMod q of Lemma 6. -/
def lemma6T (q m : ℕ) (hm : 0 < m) (π : Equiv.Perm (Fin m))
    (v₀ : ZMod q) (v : Fin m → ZMod q) (i : Fin 14) (g : Fin (2 ^ m)) : ZMod q :=
  lemma6S q m hm π v₀ v i g + ((q / 2 : ℕ) : ZMod q) * binDigit q m g (π ⟨0, hm⟩)

/-- Lemma 6 of arXiv:2107.11599v1:
For any positive even integer q, positive integer m, permutation π of {1, ..., m}, and
v_0, v_1, ..., v_m ∈ Z_q, the q-ary array pair (s, t) of size 14 × 2^m defined in Lemma 6
gives a ((14, 2^m), (12, 2^m))-ZCAP. -/
def claim_1 : Prop :=
  ∀ (q m : ℕ) (hq : 0 < q) (heven : Even q) (hm : 0 < m)
    (π : Equiv.Perm (Fin m)) (v₀ : ZMod q) (v : Fin m → ZMod q),
    haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
    IsZCAP 12 (2 ^ m)
      (fun i g => (xiRoot q) ^ (lemma6S q m hm π v₀ v i g).val)
      (fun i g => (xiRoot q) ^ (lemma6T q m hm π v₀ v i g).val)

end Audit.A4067s8
