import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2587s1

def inUnit (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def mapsUnit (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, inUnit x → inUnit y → inUnit (T x y)

def tNorm (T : ℝ → ℝ → ℝ) : Prop :=
  mapsUnit T ∧
  (∀ x y, inUnit x → inUnit y → T x y = T y x) ∧
  (∀ x y z, inUnit x → inUnit y → inUnit z → T x (T y z) = T (T x y) z) ∧
  (∀ x y z, inUnit x → inUnit y → inUnit z → y ≤ z → T x y ≤ T x z) ∧
  (∀ x, inUnit x → T x 1 = x)

def scaleLaw (T F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y s, inUnit x → inUnit y → inUnit s → T (s*x) (s*y) = F s (T x y)

def equalOnSquare (G K : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, inUnit x → inUnit y → G x y = K x y

def onPositiveSquare (G K : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, inUnit x → inUnit y →
    (0 < x → 0 < y → G x y = K x y) ∧ ((x = 0 ∨ y = 0) → G x y = 0)

def openSquare (x y : ℝ) : Prop := 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1
def upperSquare (c x y : ℝ) : Prop := c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1
def lowerPart (c x y : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ ¬ upperSquare c x y

def thresholdFamily (T F : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ x y, inUnit x → inUnit y →
    (lowerPart c x y → T x y = 0) ∧
    ((¬ openSquare x y ∨ upperSquare c x y) → T x y = min x y)) ∧
  (∀ x y, inUnit x → inUnit y →
    (lowerPart c x (x*y) → F x y = 0) ∧
    ((¬ openSquare x (x*y) ∨ upperSquare c x (x*y)) → F x y = x*y))

def drasticFamily (T F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, inUnit x → inUnit y →
    (x < 1 ∧ y < 1 → T x y = 0) ∧ (¬(x < 1 ∧ y < 1) → T x y = min x y)) ∧
  (∀ x y, inUnit x → inUnit y → (x < 1 → F x y = 0) ∧ (x = 1 → F x y = y))

def printedFamilies (T F : ℝ → ℝ → ℝ) : Prop :=
  (equalOnSquare T min ∧ equalOnSquare F (fun x y => x*y)) ∨
  (∃ b : ℝ, 0 < b ∧
    onPositiveSquare T (fun x y => (max (x^b + y^b - 1) 0)^b⁻¹) ∧
    onPositiveSquare F (fun x y => (max (x^b + (x*y)^b - 1) 0)^b⁻¹)) ∨
  (equalOnSquare T (fun x y => x*y) ∧ equalOnSquare F (fun x y => x^2*y)) ∨
  (∃ b : ℝ, b < 0 ∧
    onPositiveSquare T (fun x y => (x^b + y^b - 1)^b⁻¹) ∧
    onPositiveSquare F (fun x y => (x^b + (x*y)^b - 1)^b⁻¹)) ∨
  (∃ c : ℝ, (0 < c ∧ c < 1) ∧ thresholdFamily T F c) ∨
  drasticFamily T F

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ T F : ℝ → ℝ → ℝ, printedFamilies T F ↔ (tNorm T ∧ mapsUnit F ∧ scaleLaw T F)

end Audit.A2587s1
