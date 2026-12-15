import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s16

noncomputable def mdist (a b : Fin 6) : ℝ :=
  if a = b then 0
  else if (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) then 2
  else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) then 2
  else 1

def yPt (j : Fin 3) : Fin 6 :=
  ⟨2 + j.val, by have h := j.isLt; omega⟩

noncomputable def dpt (z : Fin 6) : Fin 6 → ℝ :=
  fun x => mdist x z

noncomputable def fj (j : Fin 3) : Fin 6 → ℝ :=
  fun x => if x = 0 ∨ x = 1 ∨ x = yPt j then 1 / 2 else 3 / 2

noncomputable def gfun : Fin 6 → ℝ :=
  fun x => if x = 0 ∨ x = 1 then 1 / 2 else if x = 5 then 3 / 2 else 1

def InDelta (f : Fin 6 → ℝ) : Prop :=
  ∀ x y, mdist x y ≤ f x + f y

def IsExtremal (f : Fin 6 → ℝ) : Prop :=
  InDelta f ∧ ∀ g : Fin 6 → ℝ, InDelta g → (∀ x, g x ≤ f x) → g = f

def IsVertex (f : Fin 6 → ℝ) : Prop :=
  IsExtremal f ∧ ∀ a b : Fin 6 → ℝ, IsExtremal a → IsExtremal b → ∀ t : ℝ, 0 < t → t < 1 → (∀ x, f x = t * a x + (1 - t) * b x) → a = f ∧ b = f

def Aset (f : Fin 6 → ℝ) : Set (Fin 6 × Fin 6) :=
  {p | f p.1 + f p.2 = mdist p.1 p.2}

def TriIso (a b c : Fin 6 → ℝ) (p q r : Fin 2 → ℝ) : Prop :=
  ∃ φ : (Fin 6 → ℝ) → (Fin 2 → ℝ),
    φ a = p ∧ φ b = q ∧ φ c = r ∧
    (∀ x ∈ convexHull ℝ {a, b, c}, ∀ y ∈ convexHull ℝ {a, b, c}, dist (φ x) (φ y) = dist x y) ∧
    (∀ x ∈ convexHull ℝ {a, b, c}, φ x ∈ convexHull ℝ {p, q, r}) ∧
    (∀ y ∈ convexHull ℝ {p, q, r}, ∃ x ∈ convexHull ℝ {a, b, c}, φ x = y)

def QuadIso (a b c d : Fin 6 → ℝ) (p q r s : Fin 2 → ℝ) : Prop :=
  ∃ φ : (Fin 6 → ℝ) → (Fin 2 → ℝ),
    φ a = p ∧ φ b = q ∧ φ c = r ∧ φ d = s ∧
    (∀ x ∈ convexHull ℝ {a, b, c, d}, ∀ y ∈ convexHull ℝ {a, b, c, d}, dist (φ x) (φ y) = dist x y) ∧
    (∀ x ∈ convexHull ℝ {a, b, c, d}, φ x ∈ convexHull ℝ {p, q, r, s}) ∧
    (∀ y ∈ convexHull ℝ {p, q, r, s}, ∃ x ∈ convexHull ℝ {a, b, c, d}, φ x = y)

def claim_1 : Prop :=
  (∀ z, IsExtremal (dpt z)) ∧
  (∀ j, IsExtremal (fj j)) ∧
  IsExtremal gfun ∧
  {f | IsVertex f} = {dpt 0, dpt 1, dpt 2, dpt 3, dpt 4, dpt 5, fj 0, fj 1, fj 2, gfun} ∧
  Aset gfun = {(0, 1), (1, 0), (0, 5), (5, 0), (1, 5), (5, 1), (2, 3), (3, 2), (2, 4), (4, 2), (3, 4), (4, 3)} ∧
  (∀ h ∈ ({dpt 0, dpt 1, dpt 5, fj 0, fj 1, fj 2} : Set (Fin 6 → ℝ)),
    ∃ p ∈ Aset gfun, Aset gfun ∩ Aset h = Aset gfun \ {p, (p.2, p.1)}) ∧
  Aset gfun ∩ Aset (fj 2) = Aset gfun \ {(2, 3), (3, 2)} ∧
  dist gfun (dpt 0) = 1 / 2 ∧
  dist gfun (dpt 1) = 1 / 2 ∧
  dist gfun (dpt 5) = 3 / 2 ∧
  dist gfun (fj 0) = 1 / 2 ∧
  dist gfun (fj 1) = 1 / 2 ∧
  dist gfun (fj 2) = 1 / 2 ∧
  (∀ i : Fin 6, i = 0 ∨ i = 1 → ∀ j : Fin 3,
    TriIso (dpt i) (fj j) gfun ![1 / 2, 0] ![0, 1 / 2] ![0, 0]) ∧
  (∀ j : Fin 3,
    QuadIso gfun (fj j) (dpt (yPt j)) (dpt 5) ![0, 0] ![0, 1 / 2] ![-1 / 2, 1] ![0, -3 / 2])

end Audit.A2824s16
