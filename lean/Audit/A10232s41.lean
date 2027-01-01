import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s41

noncomputable def uniformProb {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

def signValue (b : Bool) : ℝ :=
  if b then (1 : ℝ) else (-1 : ℝ)

noncomputable def normalizedBinaryDesign (n p : ℕ)
    (s : Fin n → Fin p → Bool) : Fin n → Fin p → ℝ :=
  fun i j => signValue (s i j) / Real.sqrt (n : ℝ)

def claim_1 : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p →
    let α := Fin n → Fin p → Bool
    (∀ i : Fin n, ∀ j : Fin p,
      uniformProb (fun s : α => s i j = true) = (1 / 2 : ℝ)) ∧
    (∀ i : Fin n, ∀ j : Fin p,
      uniformProb (fun s : α => s i j = false) = (1 / 2 : ℝ)) ∧
    (∀ t : α,
      uniformProb (fun s : α => s = t) = (1 / (2 : ℝ) ^ (n * p))) ∧
    (∀ s : α, ∀ i : Fin n, ∀ j : Fin p,
      normalizedBinaryDesign n p s i j =
        signValue (s i j) / Real.sqrt (n : ℝ)) ∧
    (∀ s : α, ∀ j : Fin p,
      (∑ i : Fin n, (normalizedBinaryDesign n p s i j) ^ 2) = (1 : ℝ))

end Audit.A10232s41
