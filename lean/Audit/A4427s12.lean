import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s12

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

abbrev OrderOfArrival (n : ℕ) := Equiv.Perm (Fin n)

def sample (σ : OrderOfArrival n) (s : ℕ) : Finset (Fin n) :=
  (univ.filter fun j : Fin n => j.val < s).image σ

noncomputable def meanOver (f : OrderOfArrival n → ℝ) :=
  (∑ σ, f σ) / Fintype.card (OrderOfArrival n)

noncomputable def budget (b : Fin m → ℝ) (s n : ℕ) (ε : ℝ) (i : Fin m) : ℝ :=
  (1 - ε) * ((s : ℝ) / n) * b i

def knownData (a : Fin m → Fin n → ℝ) (v : Fin n → ℝ)
    (σ τ : OrderOfArrival n) (l : ℕ) : Prop :=
  ∀ t : Fin n, t.val < l → v (σ t) = v (τ t) ∧ ∀ i, a i (σ t) = a i (τ t)

noncomputable def guarded (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (σ : OrderOfArrival n) (x : Fin n → ℝ) (t : Fin n) (z : ℝ) : ℝ :=
  if ∀ i, a i (σ t) * z ≤ b i - gain (a i) x (sample σ t.val) then z else 0

def active (s l t : ℕ) : Prop :=
  (∃ r : ℕ, l = 2^r * s) ∧ l ≤ t ∧ t < 2*l

def dla (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ) (ε : ℝ) (s : ℕ)
    (x : OrderOfArrival n → Fin n → ℝ) : Prop :=
  ∃ p : OrderOfArrival n → ℕ → Fin m → ℝ,
    (∀ σ τ l, knownData a v σ τ l → p σ l = p τ l) ∧
    ∀ σ (t : Fin n),
      (t.val < s → x σ (σ t) = 0) ∧
      (∀ l, active s l t.val →
        bestPrice a (budget b l n (ε * Real.sqrt (n / (l : ℝ)))) v (sample σ l) (p σ l) ∧
        x σ (σ t) = guarded a b σ (x σ) t (buy a v (p σ l) (σ t)))

def claim_1 : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ), Input a v →
  ∀ (ε : ℝ) (s : ℕ), 0 < ε → (s : ℝ) = ε * n →
  (∀ i, D * m * Real.log ((n : ℝ) / ε) / ε^2 ≤ b i) →
  ∀ x y, dla a b v ε s x → primal a b v univ y →
    (1 - C * ε) * gain v y univ ≤ meanOver (fun σ => gain v (x σ) univ)

end Audit.A4427s12
