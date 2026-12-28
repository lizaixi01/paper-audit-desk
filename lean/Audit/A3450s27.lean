import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s27

open scoped Classical
open scoped BigOperators

noncomputable def avg {α : Type} (T : Finset α) (f : α → ℝ) : ℝ :=
  (∑ a ∈ T, f a) / (T.card : ℝ)

def tupleSet {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (x : X) : Finset (Fin k → X) :=
  S.filter (fun s => s j = x)

def pairSet {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j1 jk : Fin k) (x y : X) : Finset (Fin k → X) :=
  (tupleSet S j1 x) ∩ (tupleSet S jk y)

def Homogeneous {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X), (tupleSet S j x).card = (tupleSet S j y).card

noncomputable def conv {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (h : Fin k → X → ℝ) (x : X) : ℝ :=
  avg (tupleSet S j x)
    (fun s => ∏ i ∈ Finset.univ.filter (fun i : Fin k => i ≠ j), h i (s i))

noncomputable def capConv {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (h : Fin k → X → ℝ) (x : X) : ℝ :=
  min (conv S j h x) 2

noncomputable def Kset {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j1 jk : Fin k) (x : X) : Finset X :=
  Finset.univ.filter
    (fun y : X => (pairSet S j1 jk x y).Nonempty)

noncomputable def Wval {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j1 jk : Fin k)
    (m : Fin k → X → ℝ) (x y : X) : ℝ :=
  avg (pairSet S j1 jk x y)
    (fun s => ∏ i ∈ Finset.univ.filter
      (fun i : Fin k => i ≠ j1 ∧ i ≠ jk), m i (s i))

noncomputable def assocMeasure {X : Type} [DecidableEq X]
    (p : ℝ) (U : Finset X) : X → ℝ :=
  fun z => if z ∈ U then p⁻¹ else 0

noncomputable def bernWeight {X : Type} [Fintype X]
    (p : ℝ) (U : Finset X) : ℝ :=
  p ^ U.card * (1 - p) ^ (Fintype.card X - U.card)

noncomputable def bernExpect {X : Type} [Fintype X] [DecidableEq X]
    (p : ℝ) (F : Finset X → ℝ) : ℝ :=
  ∑ U : Finset X, bernWeight p U * F U

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (n : ℕ)
    (S : Finset (Fin (n + 2) → X)),
    Homogeneous S →
    (∃ σ : ℕ, 0 < σ ∧
      ∀ x y : X,
        (pairSet S (0 : Fin (n + 2)) (Fin.last (n + 1)) x y).card = 0 ∨
        (pairSet S (0 : Fin (n + 2)) (Fin.last (n + 1)) x y).card = σ) →
    ∀ (p α : ℝ), 0 < p → p ≤ 1 → 0 < α → α ≤ 1 →
    ∀ (m : Fin (n + 2) → X → ℝ),
      (∀ (i : Fin (n + 2)) (z : X),
        i ≠ (0 : Fin (n + 2)) →
        i ≠ Fin.last (n + 1) → 0 ≤ m i z) →
      (∀ x y : X,
        Wval S (0 : Fin (n + 2)) (Fin.last (n + 1)) m x y ≤
          α * p *
            ((Kset S (0 : Fin (n + 2)) (Fin.last (n + 1)) x).card : ℝ)) →
      (∀ x : X,
        conv S (0 : Fin (n + 2))
          (fun i z =>
            if i = Fin.last (n + 1) then (1 : ℝ) else m i z) x ≤
          3 / 2) →
      ∀ x : X,
        bernExpect p
          (fun U : Finset X =>
            let hU : Fin (n + 2) → X → ℝ :=
              fun i z =>
                if i = Fin.last (n + 1) then
                  assocMeasure p U z
                else
                  m i z
            conv S (0 : Fin (n + 2)) hU x -
              capConv S (0 : Fin (n + 2)) hU x) ≤
          14 * α * Real.exp (-(1 / (14 * α)))

end Audit.A3450s27
