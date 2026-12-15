import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s15

open Classical

noncomputable def shannonH {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) : ℝ :=
  ∑ a, if f a = 0 then 0 else -f a * Real.log (f a)

structure DMC where
  dI : ℕ
  dO : ℕ
  hdI : 0 < dI
  hdO : 0 < dO
  N : Fin dO → Fin dI → ℝ
  nonneg : ∀ y x, 0 ≤ N y x
  colsum : ∀ x, ∑ y, N y x = 1

noncomputable def mutInfo {α : Type} {β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : β → α → ℝ) (p : α → ℝ) : ℝ :=
  shannonH (fun y => ∑ x, p x * M y x) - ∑ x, p x * shannonH (fun y => M y x)

def IsProbDist {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def cap {dI dO : ℕ} (N : Fin dO → Fin dI → ℝ) : ℝ :=
  sSup {r | ∃ p : Fin dI → ℝ, IsProbDist p ∧ r = mutInfo N p}

noncomputable def countOf {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (z : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun i => z i = a)).card

noncomputable def typeClassOf {dI : ℕ} {n : ℕ} (x : Fin n → Fin dI) : Finset (Fin n → Fin dI) :=
  Finset.univ.filter (fun z => decide (∀ a : Fin dI, countOf z a = countOf x a))

noncomputable def unifOn {dI : ℕ} {n : ℕ} (x : Fin n → Fin dI) : (Fin n → Fin dI) → ℝ :=
  fun z => if z ∈ typeClassOf x then 1 / ((typeClassOf x).card : ℝ) else 0

def claim_1 : Prop :=
  ∀ (K : DMC) (n : ℕ), 0 < n → ∀ x : Fin n → Fin K.dI,
    (1 / (n : ℝ)) * mutInfo (fun (y : Fin n → Fin K.dO) (z : Fin n → Fin K.dI) =>
        ∏ i, K.N (y i) (z i)) (unifOn x) < cap K.N

end Audit.A3828s15
