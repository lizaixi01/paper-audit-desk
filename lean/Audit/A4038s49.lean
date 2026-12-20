import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s49

open scoped BigOperators

variable {n m : ℕ}

noncomputable def plFit (X : Fin n → Fin m → ℝ) (b : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, X i j * b j

noncomputable def plLoss (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ) (b : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - plFit X b i)^2

noncomputable def plFeasible (t : ℝ) (b : Fin m → ℝ) : Prop :=
  (∑ j, |b j|) ≤ t ∧ ∀ j, 0 ≤ b j

noncomputable def plCorr (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (b : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, X i j * (y i - plFit X b i)

-- The second component records indices excluded after a coefficient hits zero.
abbrev PLState (m : ℕ) := (Fin m → ℝ) × (Fin m → Prop)

noncomputable def plSegment (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (p : PLState m) (d : Fin m → ℝ) (h : ℝ) : Prop :=
  let c := plCorr X y p.1
  ∃ C A : ℝ, 0 < C ∧ (∀ j, c j ≤ C) ∧
    (let active := fun j => c j = C ∧ ¬ p.2 j
     let u := plFit X d
     let a := fun j => ∑ i, X i j * u i
     let join := fun g : ℝ => 0 < g ∧ ∃ j, ¬ active j ∧
       A ≠ a j ∧ g = (C - c j) / (A - a j)
     let drop := fun g : ℝ => 0 < g ∧ ∃ j, active j ∧
       d j ≠ 0 ∧ g = -(p.1 j) / d j
     -- Unsigned columns give s_j = 1. Unit length fixes the equiangular scale.
     0 < A ∧ (∑ i, (u i)^2) = 1 ∧
     (∀ j, active j → a j = A) ∧ (∀ j, ¬ active j → d j = 0) ∧
     0 < h ∧ h ≤ C / A ∧
     (∀ g, join g → h ≤ g) ∧ (∀ g, drop g → h ≤ g) ∧
     (join h ∨ drop h ∨ h = C / A))

noncomputable def plStep (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (p q : PLState m) : Prop :=
  ∃ d h, plSegment X y p d h ∧
    (∀ j, q.1 j = p.1 j + h * d j) ∧
    (∀ j, q.2 j ↔ 0 < p.1 j ∧ q.1 j = 0)

noncomputable def plOutput (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ)
    (t : ℝ) (b : Fin m → ℝ) : Prop :=
  ∃ p, Relation.ReflTransGen (plStep X y) (fun _ => 0, fun _ => False) p ∧
    ((b = p.1 ∧ ∀ j, plCorr X y b j ≤ 0) ∨
     ((∑ j, |b j|) = t ∧ ∃ d h g, plSegment X y p d h ∧
       0 ≤ g ∧ g ≤ h ∧ ∀ j, b j = p.1 j + g * d j))

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin n → Fin m → ℝ) (y : Fin n → ℝ),
    (∑ i, y i) = 0 →
    (∀ j, (∑ i, X i j) = 0 ∧ (∑ i, (X i j)^2) = 1) →
    (∀ d, (∀ i, plFit X d i = 0) → ∀ j, d j = 0) →
    ∀ t : ℝ, 0 ≤ t → ∃ b, plOutput X y t b ∧ plFeasible t b ∧
      ∀ v, plFeasible t v → plLoss X y b ≤ plLoss X y v

end Audit.A4038s49
