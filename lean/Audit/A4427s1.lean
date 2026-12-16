import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s1

open Finset
open scoped Classical

variable {m n : ℕ}

def Input (a : Fin m → Fin n → ℝ) (v : Fin n → ℝ) : Prop :=
  (∀ t, 0 ≤ v t) ∧ ∀ i t, 0 ≤ a i t ∧ a i t ≤ 1

noncomputable def gain (v x : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ t ∈ s, v t * x t

def fits (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (s : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  (∀ t ∈ s, 0 ≤ x t ∧ x t ≤ 1) ∧ ∀ i, gain (a i) x s ≤ b i

def primal (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ)
    (s : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  fits a b s x ∧ ∀ z, fits a b s z → gain v z s ≤ gain v x s

noncomputable def cost (a : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (t : Fin n) :=
  ∑ i, p i * a i t

def dualOK (a : Fin m → Fin n → ℝ) (v : Fin n → ℝ) (s : Finset (Fin n))
    (p : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ t ∈ s, 0 ≤ y t ∧ v t ≤ cost a p t + y t

noncomputable def dualCost (b p : Fin m → ℝ) (s : Finset (Fin n)) (y : Fin n → ℝ) :=
  (∑ i, b i * p i) + ∑ t ∈ s, y t

def bestPrice (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ)
    (s : Finset (Fin n)) (p : Fin m → ℝ) : Prop :=
  ∃ y, dualOK a v s p y ∧ ∀ q z, dualOK a v s q z → dualCost b p s y ≤ dualCost b q s z

noncomputable def buy (a : Fin m → Fin n → ℝ) (v : Fin n → ℝ)
    (p : Fin m → ℝ) (t : Fin n) : ℝ :=
  if cost a p t < v t then 1 else 0

def generalPosition (a : Fin m → Fin n → ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ p, (univ.filter fun t => cost a p t = v t).card ≤ m

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ), Input a v →
  ∀ (x : Fin n → ℝ) (p : Fin m → ℝ), primal a b v univ x → bestPrice a b v univ p →
    (∀ t, buy a v p t ≤ x t) ∧
    (generalPosition a v → (univ.filter fun t => x t ≠ buy a v p t).card ≤ m)

end Audit.A4427s1
