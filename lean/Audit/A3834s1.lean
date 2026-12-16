import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3834s1

def omegaX (p : ℕ) [Fact p.Prime] (W : ℕ) (m : ℕ)
    (h : Fin m → ℤ) (X : Finset (Fin m)) : ℚ :=
  (∑ x : ZMod p,
    (∏ i : Fin m,
      if i ∈ X then
        if (W : ZMod p) * ((h i : ℤ) : ZMod p) + 1 = 0 then
          (1 : ℚ)
        else
          0
      else
        1)) / (p : ℚ)

def Delta (m : ℕ) (h : Fin m → ℤ) : ℕ :=
  ∏ i : Fin m, ∏ j : Fin m,
    if i < j then Int.natAbs (h i - h j) else 1

def Ep (p : ℕ) (W w : ℕ) (m : ℕ) (h : Fin m → ℤ) : ℚ :=
  if p ≤ w then 1 else 0

def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m) (W w : ℕ) (hW : 1 ≤ W) (hw : 1 ≤ w)
    (p : ℕ) [Fact p.Prime] (h : Fin m → ℤ)
    (hdistinct : Function.Injective h),
    (∀ i : Fin m, p ≤ w → (p : ℕ) ∣ W) →
    ∀ X : Finset (Fin m),
      (p ≤ w → X.Nonempty → omegaX p W m h X = 0) ∧
      (p ≤ w → Ep p W w m h = 1) ∧
      (p > w → X.card = 1 → omegaX p W m h X = 1 / (p : ℚ)) ∧
      (p > w → X.card ≥ 2 → omegaX p W m h X ≤ 1 / (p : ℚ)) ∧
      (X.card ≥ 2 → omegaX p W m h X ≠ 0 → (p : ℕ) ∣ Delta m h)

end Audit.A3834s1
