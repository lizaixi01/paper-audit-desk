import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s65

open Classical

noncomputable def boundOf (ρ : ℕ → ℚ) : ℕ :=
  if h : ∃ B : ℕ, ∀ i : ℕ, B < i → ρ i = 0 then Nat.find h else 0

noncomputable def suppPos (s : Finset ℕ) (ρ : ℕ → ℚ) : Finset ℕ :=
  s.filter (fun i => i ≠ 0 ∧ 0 < ρ i)

noncomputable def posFinset (ρ : ℕ → ℚ) : Finset ℕ :=
  suppPos (Finset.range (boundOf ρ + 1)) ρ

noncomputable def deltaNatS (s : Finset ℕ) (ρ : ℕ → ℚ) : ℕ :=
  if h : (suppPos s ρ).Nonempty then (suppPos s ρ).min' h else 0

noncomputable def deltaBigNatS (s : Finset ℕ) (ρ : ℕ → ℚ) : ℕ :=
  if h : (suppPos s ρ).Nonempty then (suppPos s ρ).max' h else 0

noncomputable def deltaIdxS (s : Finset ℕ) (ρ : ℕ → ℚ) : ℤ :=
  if h : (suppPos s ρ).Nonempty then ((suppPos s ρ).min' h : ℤ) else -1

noncomputable def deltaIdx (ρ : ℕ → ℚ) : ℤ :=
  deltaIdxS (posFinset ρ) ρ

noncomputable def deltaNatOf (ρ : ℕ → ℚ) : ℕ :=
  deltaNatS (posFinset ρ) ρ

noncomputable def deltaBigNatOf (ρ : ℕ → ℚ) : ℕ :=
  deltaBigNatS (posFinset ρ) ρ

def eSeq (i : ℕ) : ℕ → ℚ :=
  fun j => if j = i then 1 else 0

noncomputable def nextFirst (ρ : ℕ → ℚ) : ℕ → ℚ :=
  fun j => ρ j - ρ (deltaNatOf ρ) * eSeq (deltaNatOf ρ) j
    - ((deltaNatOf ρ : ℚ) / (deltaBigNatOf ρ : ℚ) * ρ (deltaNatOf ρ))
      * eSeq (deltaBigNatOf ρ) j

noncomputable def nextSecond (ρ : ℕ → ℚ) : ℕ → ℚ :=
  fun j => ρ j
    - ((deltaBigNatOf ρ : ℚ) / (deltaNatOf ρ : ℚ) * ρ (deltaBigNatOf ρ))
      * eSeq (deltaNatOf ρ) j
    - ρ (deltaBigNatOf ρ) * eSeq (deltaBigNatOf ρ) j

noncomputable def polyKb (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ a + (1 + lam) ^ b - 1

noncomputable def fmaxAux : ℕ → Finset ℕ → (ℕ → ℚ) → ℝ → ℝ :=
  fun fuel s ρ lam => match fuel with
  | 0 =>
      if deltaIdxS s ρ = -1 then (2 : ℝ) ^ ((ρ 0 : ℚ) : ℝ) else 0
  | fuel + 1 =>
      if deltaIdxS s ρ = -1 then (2 : ℝ) ^ ((ρ 0 : ℚ) : ℝ)
      else if (deltaNatS s ρ : ℚ) * ρ (deltaNatS s ρ)
          ≤ (deltaBigNatS s ρ : ℚ) * ρ (deltaBigNatS s ρ) then
        (polyKb (deltaNatS s ρ) (deltaBigNatS s ρ) lam)
          ^ (((ρ (deltaNatS s ρ) : ℚ) : ℝ) / (deltaBigNatS s ρ : ℝ))
          * fmaxAux fuel (s.erase (deltaNatS s ρ))
            (fun j => ρ j - ρ (deltaNatS s ρ) * eSeq (deltaNatS s ρ) j
              - ((deltaNatS s ρ : ℚ) / (deltaBigNatS s ρ : ℚ)
                  * ρ (deltaNatS s ρ)) * eSeq (deltaBigNatS s ρ) j) lam
      else
        (polyKb (deltaNatS s ρ) (deltaBigNatS s ρ) lam)
          ^ (((ρ (deltaBigNatS s ρ) : ℚ) : ℝ) / (deltaNatS s ρ : ℝ))
          * fmaxAux fuel (s.erase (deltaBigNatS s ρ))
            (fun j => ρ j
              - ((deltaBigNatS s ρ : ℚ) / (deltaNatS s ρ : ℚ)
                  * ρ (deltaBigNatS s ρ)) * eSeq (deltaNatS s ρ) j
              - ρ (deltaBigNatS s ρ) * eSeq (deltaBigNatS s ρ) j) lam

noncomputable def fmax (ρ : ℕ → ℚ) (lam : ℝ) : ℝ :=
  fmaxAux (posFinset ρ).card (posFinset ρ) ρ lam

noncomputable def claim_1 : Prop :=
  ∀ (ρ : ℕ → ℚ) (lam : ℝ), 0 < lam → (∀ i : ℕ, 0 ≤ ρ i) →
    (∃ s : Finset ℕ, ∀ i : ℕ, i ∉ s → ρ i = 0) →
    (deltaIdx ρ = -1 → fmax ρ lam = (2 : ℝ) ^ ((ρ 0 : ℚ) : ℝ)) ∧
    ((deltaIdx ρ ≠ -1 ∧ (deltaNatOf ρ : ℚ) * ρ (deltaNatOf ρ)
        ≤ (deltaBigNatOf ρ : ℚ) * ρ (deltaBigNatOf ρ)) →
      fmax ρ lam = (polyKb (deltaNatOf ρ) (deltaBigNatOf ρ) lam)
        ^ (((ρ (deltaNatOf ρ) : ℚ) : ℝ) / (deltaBigNatOf ρ : ℝ))
        * fmax (nextFirst ρ) lam) ∧
    ((deltaIdx ρ ≠ -1 ∧ (deltaBigNatOf ρ : ℚ) * ρ (deltaBigNatOf ρ)
        ≤ (deltaNatOf ρ : ℚ) * ρ (deltaNatOf ρ)) →
      fmax ρ lam = (polyKb (deltaNatOf ρ) (deltaBigNatOf ρ) lam)
        ^ (((ρ (deltaBigNatOf ρ) : ℚ) : ℝ) / (deltaNatOf ρ : ℝ))
        * fmax (nextSecond ρ) lam)

end Audit.A3757s65
