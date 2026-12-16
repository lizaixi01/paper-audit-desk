import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s3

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

abbrev OrderOfArrival (n : ℕ) := Equiv.Perm (Fin n)

def sample (σ : OrderOfArrival n) (s : ℕ) : Finset (Fin n) :=
  (univ.filter fun j : Fin n => j.val < s).image σ

noncomputable def meanOver (f : OrderOfArrival n → ℝ) :=
  (∑ σ, f σ) / Fintype.card (OrderOfArrival n)

def sampleSize (ε : ℝ) (s n : ℕ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ (s : ℝ) = ε * n

noncomputable def budget (b : Fin m → ℝ) (s n : ℕ) (ε : ℝ) (i : Fin m) : ℝ :=
  (1 - ε) * ((s : ℝ) / n) * b i

def sufficient (b : Fin m → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ i, 6 * m * Real.log ((n : ℝ) / ε) / ε^3 ≤ b i

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ), Input a v →
  ∀ (ε : ℝ) (s : ℕ), sampleSize ε s n → sufficient b n ε → generalPosition a v →
  ∀ p : OrderOfArrival n → Fin m → ℝ,
    (∀ σ, bestPrice a (budget b s n ε) v (sample σ s) (p σ)) →
  ∀ x, primal a b v univ x →
    1 - ε ≤ meanOver (fun σ => if (1 - 3 * ε) * gain v x univ ≤ gain v (buy a v (p σ)) univ
      then 1 else 0)

end Audit.A4427s3
