import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s16

noncomputable def d6 : Fin 6 → Fin 6 → ℝ := fun a b =>
  if a = b then 0
  else if ((a.val = 0 ∨ a.val = 1) ∧ b.val = 5) ∨
      ((b.val = 0 ∨ b.val = 1) ∧ a.val = 5) ∨
      (2 ≤ a.val ∧ a.val ≤ 4 ∧ 2 ≤ b.val ∧ b.val ≤ 4) then 2
  else 1

noncomputable def distFun : Fin 6 → Fin 6 → ℝ := fun z a => d6 a z

noncomputable def fvertex : Fin 3 → Fin 6 → ℝ := fun j a =>
  if a.val = 0 ∨ a.val = 1 ∨ a.val = 2 + j.val then (1 / 2 : ℝ) else 3 / 2

noncomputable def gfun : Fin 6 → ℝ := fun a =>
  if a.val = 0 ∨ a.val = 1 then (1 / 2 : ℝ)
  else if a.val = 5 then 3 / 2
  else 1

def xPt : Fin 2 → Fin 6 := fun i => ⟨i.val, by have h := i.isLt; omega⟩

def yPt : Fin 3 → Fin 6 := fun j => ⟨2 + j.val, by have h := j.isLt; omega⟩

def InD : (Fin 6 → ℝ) → Prop := fun f => ∀ x y : Fin 6, d6 x y ≤ f x + f y

def Extremal : (Fin 6 → ℝ) → Prop := fun f =>
  InD f ∧ ∀ g : Fin 6 → ℝ, InD g → (∀ x : Fin 6, g x ≤ f x) → ∀ x : Fin 6, g x = f x

def EdgeAdj : (Fin 6 → ℝ) → Fin 6 → Fin 6 → Prop := fun f a b => f a + f b = d6 a b

noncomputable def claim_1 : Prop :=
  (∀ a b : Fin 6, a ≠ b →
    (d6 a b = 2 ↔
      (((a.val = 0 ∨ a.val = 1) ∧ b.val = 5) ∨
       ((b.val = 0 ∨ b.val = 1) ∧ a.val = 5) ∨
       (2 ≤ a.val ∧ a.val ≤ 4 ∧ 2 ≤ b.val ∧ b.val ≤ 4)))) ∧
  (∀ a b : Fin 6, a ≠ b → d6 a b = 1 ∨ d6 a b = 2) ∧
  (∀ a : Fin 6, d6 a a = 0) ∧
  (∀ z : Fin 6, Extremal (distFun z)) ∧
  (∀ j : Fin 3, Extremal (fvertex j)) ∧
  Extremal gfun ∧
  (∀ (j : Fin 3) (z : Fin 6), fvertex j ≠ distFun z) ∧
  (∀ z : Fin 6, gfun ≠ distFun z) ∧
  (∀ j k : Fin 3, j ≠ k → fvertex j ≠ fvertex k) ∧
  (∀ j : Fin 3, fvertex j ≠ gfun) ∧
  (∀ a b : Fin 6, EdgeAdj gfun a b ↔
    a ≠ b ∧
      (((a.val ≤ 1 ∨ a.val = 5) ∧ (b.val ≤ 1 ∨ b.val = 5)) ∨
       (2 ≤ a.val ∧ a.val ≤ 4 ∧ 2 ≤ b.val ∧ b.val ≤ 4))) ∧
  (∀ a b : Fin 6, a ≠ b → EdgeAdj gfun a b →
    ∃ w : Fin 6 → ℝ,
      (w = distFun 0 ∨ w = distFun 1 ∨ w = distFun 5 ∨ ∃ j : Fin 3, w = fvertex j) ∧
      ∀ u v : Fin 6,
        (EdgeAdj gfun u v ∧ EdgeAdj w u v) ↔
        (EdgeAdj gfun u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))) ∧
  (∀ u v : Fin 6,
    (EdgeAdj gfun u v ∧ EdgeAdj (fvertex 2) u v) ↔
    (EdgeAdj gfun u v ∧ ¬ (((u.val = 2 ∧ v.val = 3)) ∨ ((u.val = 3 ∧ v.val = 2))))) ∧
  dist gfun (distFun 5) = 3 / 2 ∧
  dist gfun (distFun 0) = 1 / 2 ∧
  dist gfun (distFun 1) = 1 / 2 ∧
  (∀ j : Fin 3, dist gfun (fvertex j) = 1 / 2) ∧
  (∀ (i : Fin 2) (j : Fin 3),
    Nonempty
      (↥(convexHull ℝ ({distFun (xPt i), fvertex j, gfun} : Set (Fin 6 → ℝ))) ≃ᵢ
       ↥(convexHull ℝ ({![(1 : ℝ) / 2, 0], ![0, (1 : ℝ) / 2], ![0, 0]} : Set (Fin 2 → ℝ))))) ∧
  (∀ j : Fin 3,
    Nonempty
      (↥(convexHull ℝ ({gfun, fvertex j, distFun (yPt j), distFun 5} : Set (Fin 6 → ℝ))) ≃ᵢ
       ↥(convexHull ℝ ({![(0 : ℝ), 0], ![0, (1 : ℝ) / 2], ![-(1 : ℝ) / 2, 1], ![0, -(3 : ℝ) / 2]} : Set (Fin 2 → ℝ)))))

end Audit.A2824s16
