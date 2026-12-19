import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s31

-- Column order of Tables 5–7: bottom, x1, x2, x3, x4, e1, x5, x6,
-- a, x7, x8, x9, e2, x10, x11, top.
abbrev Node := Fin 16

-- Principal upper sets read from Figure 1, lattice L1.
def firstUps : Node → List ℕ :=
  ![List.range 16,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    [2,3,4,5,6,7,8,9,10,11,12,13,14,15],[3,4,8,9,10,11,12,13,14,15],
    [4,8,9,11,12,13,14,15],[4,5,6,7,8,9,11,12,13,14,15],
    [6,7,8,11,12,13,14,15],[7,11,12,13,14,15],[8,11,12,13,14,15],
    [9,12,13,14,15],[10,14,15],[11,12,13,14,15],[12,13,14,15],[13,14,15],[14,15],[15]]

def secondUps : Node → List ℕ :=
  ![List.range 16,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    [2,3,4,5,6,7,8,9,11,12,13,14,15],[3,4,8,9,11,12,13,14,15],
    [4,8,9,11,12,13,14,15],[4,5,6,7,8,9,11,12,13,14,15],
    [6,7,8,11,12,13,14,15],[7,11,12,13,14,15],[8,11,12,13,14,15],
    [9,12,13,14,15],[10,14,15],[11,12,13,14,15],[12,13,14,15],[13,14,15],[14,15],[15]]

abbrev Levels := Node → List ℕ
def leTab (L : Levels) (i j : Node) := j.val ∈ L i
def comp (L : Levels) (i j : Node) := leTab L i j ∨ leTab L j i

def zone (f : Node → ℤ) (x y : Node) :=
  ((0 ≤ f x ∧ f x ≤ f 8) ∧ (0 ≤ f y ∧ f y ≤ f 8)) ∨ (f x ≤ 0 ∧ f y ≤ 0)
def commonTerm (f : Node → ℤ) (x z : Node) :=
  f x ≠ 0 ∧ f z ≠ 0 ∧ ∃ t, f x = f z + f t ∧ 0 < f z * f t

def condI (f : Node → ℤ) :=
  ∀ x y, zone f x y → (∃ j, f j = min (f x+f y) (f 8)) ∨ min (f x+f y) (f 8) < f 0
def condII (L : Levels) (f : Node → ℤ) :=
  ∀ x y, zone f x y → (∃ z, commonTerm f x z ∧ commonTerm f y z) → comp L x y
def condIII (L : Levels) (f : Node → ℤ) :=
  ∀ x y, f x < 0 → 0 < f y → f y ≤ f 8 → leTab L x 5 → x ≠ 5 → comp L x y
def condIV (L : Levels) (f : Node → ℤ) :=
  ∀ x y, (f 8 ≤ f x ∧ f x < f y) ∨ (f x < 0 ∧ 0 < f 8 ∧ f 8 ≤ f y) → comp L x y
def condV (L : Levels) (f : Node → ℤ) :=
  ∀ x y, 0 < f x → f x < f 8 → 0 < f y → f y < f 8 →
    0 < f x + f y → f x + f y ≤ f 8 → ∀ z, f z=f x+f y → comp L z 8

def third : Node → ℤ := ![-11,-8,-4,6,12,0,9,14,15,13,11,17,18,20,22,24]
def fourth : Node → ℤ := ![-11,-8,-4,6,12,0,9,14,15,13,19,17,18,20,22,24]

-- The failing function is called f₃ in print, while the inequalities
-- in the same sentence use f₄. Retain both subscripts.
def claim_1 : Prop :=
  condI fourth ∧ condII firstUps fourth ∧ condIII firstUps fourth ∧
    condV firstUps fourth ∧ ¬condIV secondUps third ∧
    fourth 8 < fourth 11 ∧ fourth 11 < fourth 13 ∧ ¬comp firstUps 10 13

end Audit.A5169s31
