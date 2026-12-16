import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s10

def Uniform {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (r : ℕ) : Prop :=
  ∀ e ∈ E, e.card = r

def Regular {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (d : ℕ) : Prop :=
  ∀ v : α, (E.filter fun e => v ∈ e).card = d

def Codegree {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (u v : α) : ℕ :=
  (E.filter fun e => {u, v} ⊆ e).card

def LittleOCodegree {α : Type*} [DecidableEq α] (E : Finset (Finset α)) : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∀ u v : α, (Codegree E u v : ℝ) ≤ c * (m : ℝ)

def IsMatching {α : Type*} [DecidableEq α] (E : Finset (Finset α))
    (M : Finset (Finset α)) : Prop :=
  M ⊆ E ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ r : ℕ,
      ∃ N D : ℕ,
        ∀ n d : ℕ, N ≤ n → D ≤ d →
          ∀ α : Type*, ∀ instFintype : Fintype α,
            Fintype.card α = n →
            letI := instFintype
            letI : DecidableEq α := Classical.decEq α
            ∃ E : Finset (Finset α),
              Uniform E r ∧
              Regular E d ∧
              LittleOCodegree E ∧
              ∃ M : Finset (Finset α),
                IsMatching E M ∧
                (M.card : ℝ) = (1 - ε) * (n : ℝ) / (r : ℝ)

end Audit.A2924s10
