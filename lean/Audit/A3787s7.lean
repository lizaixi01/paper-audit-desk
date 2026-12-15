import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3787s7

noncomputable def zeta (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

noncomputable def accf {L : ℕ} (X Y : Fin L → ℂ) (u : ℤ) : ℂ :=
  ∑ i : Fin L, ∑ j : Fin L,
    if (i.val : ℤ) - (j.val : ℤ) = u then X i * star (Y j) else 0

noncomputable def aacf {L : ℕ} (X : Fin L → ℂ) (u : ℤ) : ℂ :=
  accf X X u

def IsZCP (L Z : ℕ) (A B : Fin L → ℂ) : Prop :=
  (∀ u : ℤ, u = 0 → aacf A u + aacf B u = 2 * (L : ℂ)) ∧
  (∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 → aacf A u + aacf B u = 0)

noncomputable def accf2 {L₁ L₂ : ℕ}
    (X Y : Fin L₁ × Fin L₂ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  ∑ i : Fin L₁, ∑ j : Fin L₁, ∑ g : Fin L₂, ∑ h : Fin L₂,
    if (i.val : ℤ) - (j.val : ℤ) = u₁ ∧ (g.val : ℤ) - (h.val : ℤ) = u₂
      then X (i, g) * star (Y (j, h)) else 0

noncomputable def aacf2 {L₁ L₂ : ℕ}
    (X : Fin L₁ × Fin L₂ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  accf2 X X u₁ u₂

def IsZCAP (L₁ L₂ Z₁ Z₂ : ℕ) (S T : Fin L₁ × Fin L₂ → ℂ) : Prop :=
  (∀ u₁ u₂ : ℤ, u₁ = 0 → u₂ = 0 →
    aacf2 S u₁ u₂ + aacf2 T u₁ u₂ = 2 * ((L₁ * L₂ : ℕ) : ℂ)) ∧
  (∀ u₁ u₂ : ℤ, 0 ≤ |u₁| → |u₁| < (Z₁ : ℤ) → 0 ≤ |u₂| → |u₂| < (Z₂ : ℤ) →
    (u₁, u₂) ≠ (0, 0) → aacf2 S u₁ u₂ + aacf2 T u₁ u₂ = 0)

def bit (m i k : ℕ) : ℕ :=
  (i / 2 ^ (m - 1 - k)) % 2

def lenA (m t' v : ℕ) (dα : ℕ → ZMod 2) : ℕ :=
  2 ^ (m - 1) +
    (∑ α ∈ Finset.Icc (t' + 1) (m - 1), (dα α).val * 2 ^ (α - 1)) +
    2 ^ v

def aSeq (m t' : ℕ) (perm1 : ℕ → ℕ) (p : ℕ → ZMod 2) (p0 : ZMod 2)
    (i : ℕ) : ZMod 2 :=
  (∑ k ∈ Finset.Icc 1 (t' - 1),
      (bit m i (perm1 k) : ZMod 2) * (bit m i (perm1 (k + 1)) : ZMod 2)) +
  (∑ k ∈ Finset.Icc 1 m, p k * (bit m i k : ZMod 2)) + p0

def bSeq (m t' : ℕ) (perm1 : ℕ → ℕ) (p : ℕ → ZMod 2) (p0 : ZMod 2)
    (i : ℕ) : ZMod 2 :=
  aSeq m t' perm1 p p0 i + (bit m i (perm1 1) : ZMod 2)

def cSeq (q n : ℕ) (perm2 : ℕ → ℕ) (vseq : ℕ → ZMod q) (v0 : ZMod q)
    (g : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) *
      (∑ l ∈ Finset.Icc 1 (n - 1),
        (bit n g (perm2 l) : ZMod q) * (bit n g (perm2 (l + 1)) : ZMod q)) +
    (∑ l ∈ Finset.Icc 1 n, vseq l * (bit n g l : ZMod q)) + v0

def dSeq (q n : ℕ) (perm2 : ℕ → ℕ) (vseq : ℕ → ZMod q) (v0 : ZMod q)
    (g : ℕ) : ZMod q :=
  cSeq q n perm2 vseq v0 g +
    ((q / 2 : ℕ) : ZMod q) * (bit n g (perm2 1) : ZMod q)

def sSeq (q n m t' : ℕ) (perm1 perm2 : ℕ → ℕ)
    (p : ℕ → ZMod 2) (p0 : ZMod 2) (vseq : ℕ → ZMod q) (v0 : ZMod q)
    (g i : ℕ) : ZMod q :=
  ((q / 2 : ℕ) : ZMod q) *
      (∑ l ∈ Finset.Icc 1 (n - 1),
        (bit n g (perm2 l) : ZMod q) * (bit n g (perm2 (l + 1)) : ZMod q)) +
    (∑ l ∈ Finset.Icc 1 n,
      (((1 : ZMod q) - 2 * (bit m i (perm1 1) : ZMod q)) * vseq l) *
        (bit n g l : ZMod q)) +
    ((q / 2 : ℕ) : ZMod q) * (bit n g (perm2 n) : ZMod q) *
      (bit m i (perm1 1) : ZMod q) +
    ((q / 2 : ℕ) : ZMod q) *
      (∑ k ∈ Finset.Icc 1 (t' - 1),
        (bit m i (perm1 k) : ZMod q) * (bit m i (perm1 (k + 1)) : ZMod q)) +
    (((q / 2 : ℕ) : ZMod q) * (n : ZMod q) - 2 * v0 -
      (∑ l ∈ Finset.Icc 1 n, vseq l)) * (bit m i (perm1 1) : ZMod q) +
    (∑ k ∈ Finset.Icc 1 m,
      (((q / 2 : ℕ) : ZMod q) * ((p k).val : ZMod q)) *
        (bit m i k : ZMod q)) +
    (((q / 2 : ℕ) : ZMod q) * (p0.val : ZMod q))

def tSeq (q n m t' : ℕ) (perm1 perm2 : ℕ → ℕ)
    (p : ℕ → ZMod 2) (p0 : ZMod 2) (vseq : ℕ → ZMod q) (v0 : ZMod q)
    (g i : ℕ) : ZMod q :=
  sSeq q n m t' perm1 perm2 p p0 vseq v0 i g +
    ((q / 2 : ℕ) : ZMod q) * (bit n g (perm2 1) : ZMod q)

def claim_1 : Prop :=
  ∀ (q n m t' v : ℕ), 0 < q → v < t' → t' < m →
    ∀ (dα : ℕ → ZMod 2) (perm1 perm2 : ℕ → ℕ)
      (p : ℕ → ZMod 2) (p0 : ZMod 2) (vseq : ℕ → ZMod q) (v0 : ZMod q),
      (∀ k : ℕ, 0 ≤ k → k < m → (p k).val < 2) →
      (∀ l : ℕ, 0 ≤ l → l < n → (vseq l).val < q) →
      IsZCP (2 ^ n) (2 ^ n)
        (fun g : Fin (2 ^ n) => zeta q ^ (cSeq q n perm2 vseq v0 g.val).val)
        (fun g : Fin (2 ^ n) => zeta q ^ (dSeq q n perm2 vseq v0 g.val).val) →
      IsZCP (lenA m t' v dα) (2 ^ (t' - 1) + 2 ^ v)
        (fun i : Fin (lenA m t' v dα) =>
          zeta 2 ^ (aSeq m t' perm1 p p0 i.val).val)
        (fun i : Fin (lenA m t' v dα) =>
          zeta 2 ^ (bSeq m t' perm1 p p0 i.val).val) →
      IsZCAP (2 ^ n) (lenA m t' v dα) (2 ^ n) (2 ^ (t' - 1) + 2 ^ v)
        (fun gi : Fin (2 ^ n) × Fin (lenA m t' v dα) =>
          zeta q ^ (sSeq q n m t' perm1 perm2 p p0 vseq v0 gi.1.val gi.2.val).val)
        (fun gi : Fin (2 ^ n) × Fin (lenA m t' v dα) =>
          zeta q ^ (tSeq q n m t' perm1 perm2 p p0 vseq v0 gi.1.val gi.2.val).val)

end Audit.A3787s7
