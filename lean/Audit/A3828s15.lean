import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s15

open BigOperators

noncomputable def letterCounts (d n : ℕ) (x : Fin n → Fin d) : Fin d → ℕ :=
  fun i => (Finset.univ.filter (fun j => x j = i)).card

noncomputable def inputTypeClasses (d n : ℕ) : Finset (Fin d → ℕ) :=
  Finset.image (letterCounts d n) Finset.univ

noncomputable def itcStrings (d n : ℕ) (c : Fin d → ℕ) : Finset (Fin n → Fin d) :=
  Finset.univ.filter (fun x => letterCounts d n x = c)

noncomputable def uniformOnITC (d n : ℕ) (c : Fin d → ℕ) : (Fin n → Fin d) → ℝ :=
  fun x => if x ∈ itcStrings d n c then 1 / ((itcStrings d n c).card : ℝ) else 0

noncomputable def channelPow (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ) (n : ℕ) :
    (Fin n → Fin dO) → (Fin n → Fin dI) → ℝ :=
  fun y x => ∏ i : Fin n, N (y i) (x i)

noncomputable def shannonEntropy (α : Type*) [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ i : α, p i * Real.logb 2 (p i)

noncomputable def channelOutputDist (α β : Type*) [Fintype α] [Fintype β]
    (N : β → α → ℝ) (p : α → ℝ) : β → ℝ :=
  fun y => ∑ x : α, p x * N y x

noncomputable def jointDist (α β : Type*) [Fintype α] [Fintype β]
    (N : β → α → ℝ) (p : α → ℝ) : α × β → ℝ :=
  fun xy => p xy.1 * N xy.2 xy.1

noncomputable def inputOutputMutualInfo (α β : Type*) [Fintype α] [Fintype β]
    (N : β → α → ℝ) (p : α → ℝ) : ℝ :=
  shannonEntropy α p + shannonEntropy β (channelOutputDist α β N p)
    - shannonEntropy (α × β) (jointDist α β N p)

noncomputable def shannonCapacity (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ) : ℝ :=
  sSup (inputOutputMutualInfo (Fin dI) (Fin dO) N ''
    {p : Fin dI → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x : Fin dI, p x = 1})

noncomputable def itcCapacity (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ) (n : ℕ)
    (c : Fin dI → ℕ) : ℝ :=
  (1 / (n : ℝ)) * inputOutputMutualInfo (Fin n → Fin dI) (Fin n → Fin dO)
    (channelPow dI dO N n) (uniformOnITC dI n c)

def claim_1 : Prop :=
  ∀ (dI dO : ℕ) (N : Fin dO → Fin dI → ℝ),
    (∀ y x, 0 ≤ N y x) →
    (∀ x, ∑ y : Fin dO, N y x = 1) →
    ∀ (n : ℕ), 0 < n →
    ∀ c ∈ inputTypeClasses dI n,
      itcCapacity dI dO N n c < shannonCapacity dI dO N

end Audit.A3828s15
