import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s13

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

abbrev Policy := (d N : ℕ) → (Fin d → ℝ) → (Fin d → Fin N → ℝ) →
  (Fin N → ℝ) → Fin N → ℝ

def online (A : Policy) : Prop :=
  ∀ d N, 0 < d → 0 < N → ∀ (b : Fin d → ℝ), (∀ i, 0 ≤ b i) →
    ∀ (a : Fin d → Fin N → ℝ) (v : Fin N → ℝ), Input a v →
    fits a b univ (A d N b a v) ∧
    ∀ (a' : Fin d → Fin N → ℝ) (v' : Fin N → ℝ), Input a' v' →
      ∀ t : Fin N, (∀ j ≤ t, v j = v' j ∧ ∀ i, a i j = a' i j) →
        A d N b a v t = A d N b a' v' t

noncomputable def revenue (A : Policy) (a : Fin m → Fin n → ℝ)
    (b : Fin m → ℝ) (v : Fin n → ℝ) :=
  (∑ σ : OrderOfArrival n,
    gain (v ∘ σ) (A m n b (fun i => a i ∘ σ) (v ∘ σ)) univ) /
      Fintype.card (OrderOfArrival n)

def claim_1 : Prop :=
  ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ A : Policy, online A →
    ∃ (m n : ℕ) (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ) (v x : Fin n → ℝ) (B : ℝ),
      1 < m ∧ 0 < n ∧ Input a v ∧ 0 < B ∧ IsLeast (Set.range b) B ∧
      B ≤ Real.log m / ε^2 ∧ primal a b v univ x ∧
      revenue A a b v < (1 - c * ε) * gain v x univ

end Audit.A4427s13
