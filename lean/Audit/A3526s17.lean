import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s17

def FracValues (n : ℕ) (ℱ : Finset (Finset (Fin n))) : Set ℝ :=
  { r | ∃ w : Finset (Fin n) → ℝ,
      (∀ F ∈ ℱ, 0 ≤ w F ∧ w F ≤ 1) ∧
      (∀ i : Fin n, ∑ F ∈ ℱ.filter (fun F => i ∈ F), w F ≤ 1) ∧
      r = ∑ F ∈ ℱ, w F }

noncomputable def nuStar (n : ℕ) (ℱ : Finset (Finset (Fin n))) : ℝ :=
  sSup (FracValues n ℱ)

def deltaD (n d : ℕ) (ℱ : Finset (Finset (Fin n))) : ℕ :=
  let counts := (Finset.univ.powersetCard d).image
    (fun S => (ℱ.filter (fun F => S ⊆ F)).card)
  if h : counts.Nonempty then counts.min' h else 0

noncomputable def mStar (n k s : ℕ) : ℕ :=
  let fams : Finset (Finset (Finset (Fin n))) := Finset.univ.filter
    (fun ℱ => (∀ F ∈ ℱ, F.card = k) ∧ nuStar n ℱ < (s : ℝ) + 1)
  let vals := fams.image Finset.card
  if h : vals.Nonempty then vals.max' h else 0

noncomputable def mDStar (n k s d : ℕ) : ℕ :=
  let fams : Finset (Finset (Finset (Fin n))) := Finset.univ.filter
    (fun ℱ => (∀ F ∈ ℱ, F.card = k) ∧ nuStar n ℱ < (s : ℝ) + 1)
  let vals := fams.image (deltaD n d)
  if h : vals.Nonempty then vals.max' h else 0

def claim_1 : Prop :=
  ∀ n k s d : ℕ,
    0 < n → 0 < k → 0 < s → n ≥ k * (s + 1) → d ≤ k - 1 →
    mDStar n k s d ≤ mStar (n - d) (k - d) s

end Audit.A3526s17
