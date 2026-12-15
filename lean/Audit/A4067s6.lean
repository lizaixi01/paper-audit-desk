import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4067s6

noncomputable def phaseValue (q : ℕ) (x : ℚ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (q : ℂ))

noncomputable def seqCorr {L : ℕ} (v : Fin L → ℂ) (u : ℤ) : ℂ :=
  ∑ i : Fin L, ∑ j : Fin L,
    if (j.val : ℤ) = (i.val : ℤ) + u then v j * star (v i) else 0

noncomputable def arrayCorr {R C : ℕ} (v : Fin R → Fin C → ℂ)
    (u w : ℤ) : ℂ :=
  ∑ i : Fin R, ∑ g : Fin C, ∑ j : Fin R, ∑ h : Fin C,
    if (j.val : ℤ) = (i.val : ℤ) + u ∧
        (h.val : ℤ) = (g.val : ℤ) + w then
      v j h * star (v i g)
    else 0

def sequencePair {L : ℕ} (q Z : ℕ) (a b : Fin L → Fin q) : Prop :=
  Z ≤ L ∧
  seqCorr (fun i => phaseValue q (a i).val) 0 +
      seqCorr (fun i => phaseValue q (b i).val) 0 = 2 * (L : ℂ) ∧
  ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 →
    seqCorr (fun i => phaseValue q (a i).val) u +
      seqCorr (fun i => phaseValue q (b i).val) u = 0

def residueArray {R C : ℕ} (q : ℕ) (v : Fin R → Fin C → ℚ) : Prop :=
  ∀ i g, ∃ r : Fin q, ∃ k : ℤ, v i g = (r.val : ℚ) + (q : ℚ) * (k : ℚ)

def arrayPair {R C : ℕ} (q Z W : ℕ)
    (s t : Fin R → Fin C → ℚ) : Prop :=
  residueArray q s ∧ residueArray q t ∧
  arrayCorr (fun i g => phaseValue q (s i g)) 0 0 +
      arrayCorr (fun i g => phaseValue q (t i g)) 0 0 =
        2 * (R : ℂ) * (C : ℂ) ∧
  ∀ u w : ℤ, |u| < (Z : ℤ) → |w| < (W : ℤ) → (u, w) ≠ (0, 0) →
    arrayCorr (fun i g => phaseValue q (s i g)) u w +
      arrayCorr (fun i g => phaseValue q (t i g)) u w = 0

def bitSum (a b : Fin 2) : ℚ := ((a.val + b.val) % 2 : ℕ)

def firstArray {q R C : ℕ} (a b : Fin R → Fin 2)
    (c d : Fin C → Fin q) (i : Fin R) (g : Fin C) : ℚ :=
  (c g).val - ((d g.rev).val + (c g).val : ℚ) * bitSum (a i) (b i) +
    (q : ℚ) / 2 * (a i).val

def secondArray {q R C : ℕ} (a b : Fin R → Fin 2)
    (c d : Fin C → Fin q) (i : Fin R) (g : Fin C) : ℚ :=
  (d g).val - ((d g.rev).val + (c g).val : ℚ) * bitSum (a i) (b i) +
    (q : ℚ) / 2 * (a i).val

def claim_1 : Prop :=
  ∀ (q L₁ L₂ Z₁ Z₂ : ℕ), 0 < q →
    ∀ (a b : Fin L₁ → Fin 2) (c d : Fin L₂ → Fin q),
      sequencePair 2 Z₁ a b → sequencePair q Z₂ c d →
      let s := firstArray a b c d
      let t := secondArray a b c d
      arrayPair q Z₁ Z₂ s t ∧
        (L₁ = Z₁ → L₂ = Z₂ → arrayPair q L₁ L₂ s t)

end Audit.A4067s6
