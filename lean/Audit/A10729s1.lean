import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Image

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10729s1

open scoped BigOperators Classical

abbrev Stations (m : ℕ) := Fin m → ℝ
abbrev Rates (n m : ℕ) := Fin n → Fin m → ℝ
variable {n m : ℕ}

def dualModel (R : Rates n m) (D : Stations m → ℝ) : Prop :=
  ∀ u, ∃ F G : ℝ,
    IsGreatest ((fun x : Rates n m =>
       ∑ i, ∑ j, x i j * (Real.log (R i j) - u j)) ''
       {x | (∀ i, ∑ j, x i j = 1) ∧ ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1}) F ∧
    IsGreatest ((fun k : Stations m =>
       ∑ j, k j * (u j - Real.log (k j))) ''
       {k | ∀ j, 0 ≤ k j ∧ k j ≤ (n : ℝ)}) G ∧ D u = F + G

noncomputable def demand (a : Fin n → Fin m) (j : Fin m) : ℝ :=
  ((Finset.univ.filter (fun i => a i = j)).card : ℝ)

noncomputable def offered (n : ℕ) (u : Stations m) (j : Fin m) : ℝ :=
  min (n : ℝ) (Real.exp (u j - 1))

def trajectory (R : Rates n m) (D : Stations m → ℝ) (μ K : ℕ → Stations m)
    (choice : ℕ → Fin n → Fin m) (step γ target εt : ℕ → ℝ)
    (lo hi ε β ρ : ℝ) : Prop :=
  0 < lo ∧ hi < 2 ∧ 0 < ε ∧ 0 < β ∧ β < 1 ∧ 1 < ρ ∧
  ∀ t : ℕ,
    (∀ i j, Real.log (R i j) - μ t j ≤
      Real.log (R i (choice t i)) - μ t (choice t i)) ∧
    (∀ j, 0 ≤ K t j ∧ K t j ≤ (n : ℝ)) ∧
    (∀ j, K (t+1) j = offered n (μ t) j) ∧
    (∀ j, μ (t+1) j = μ t j - step t * (K t j - demand (choice t) j)) ∧
    lo ≤ γ t ∧ γ t ≤ hi ∧ 0 < step t ∧
    (∃ best, IsLeast {v | ∃ r : ℕ, r ≤ t ∧ v = D (μ r)} best ∧
       target t = best - εt t) ∧
    (let sq := ∑ j, (offered n (μ t) j - demand (choice t) j)^2
     0 < sq ∧ step t = γ t * ((D (μ t) - target t) / sq)) ∧
    εt (t+1) = if D (μ (t+1)) ≤ D (μ t) then ρ * εt t else max (β * εt t) ε

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (R : Rates n m), (∀ i j, 0 < R i j) →
    ∀ (D : Stations m → ℝ), dualModel R D →
    ∀ (μ K : ℕ → Stations m) (choice : ℕ → Fin n → Fin m)
      (step γ target εt : ℕ → ℝ) (lo hi ε β ρ : ℝ),
    trajectory R D μ K choice step γ target εt lo hi ε β ρ →
    ∀ optimum : ℝ, IsGLB (Set.range D) optimum →
      ∃ v : ℝ, IsGLB (Set.range (fun t => D (μ t))) v ∧ v ≤ optimum + ε

end Audit.A10729s1
