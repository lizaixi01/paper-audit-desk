import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s4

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

abbrev OrderOfArrival (n : ℕ) := Equiv.Perm (Fin n)

def sample (σ : OrderOfArrival n) (s : ℕ) : Finset (Fin n) :=
  (univ.filter fun j : Fin n => j.val < s).image σ

noncomputable def meanOver (f : OrderOfArrival n → ℝ) :=
  (∑ σ, f σ) / Fintype.card (OrderOfArrival n)

def sampleSize (ε : ℝ) (s n : ℕ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ (s : ℝ) = ε * n

noncomputable def budget (b : Fin m → ℝ) (s n : ℕ) (ε : ℝ) (i : Fin m) : ℝ :=
  (1 - ε) * ((s : ℝ) / n) * b i

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ), Input a v →
  ∀ (ε : ℝ) (s : ℕ), sampleSize ε s n →
  ∀ (x : Fin n → ℝ) (z : OrderOfArrival n → Fin n → ℝ), primal a b v univ x →
    (∀ σ, primal a (budget b s n ε) v (sample σ s) (z σ)) →
    meanOver (fun σ => gain v (z σ) (sample σ s)) ≤ ε * gain v x univ

end Audit.A4427s4
