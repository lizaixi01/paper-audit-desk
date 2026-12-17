import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s7

private noncomputable def hamWt {α : Type} [Zero α] [DecidableEq α] {n : ℕ}
    (v : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

private noncomputable def hermInner {F : Type} [Field F] {n : ℕ}
    (u v : Fin n → F) : F :=
  ∑ i : Fin n, u i * (v i) ^ 2

private noncomputable def isQuantumLinear {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  k ≤ n ∧
  Nat.card C = 2 ^ (n - k) ∧
  (∀ u ∈ C, ∀ v ∈ C, hermInner u v = 0) ∧
  (∀ v : Fin n → F, (∀ u ∈ C, hermInner u v = 0) → v ∉ C → d ≤ hamWt v)

private noncomputable def suppVec {F : Type} [Zero F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) : Fin n → ZMod 2 :=
  fun i => if c i ≠ 0 then 1 else 0

private noncomputable def inSuppDual {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (w : Fin n → ZMod 2) : Prop :=
  ∀ c ∈ C, ∑ i : Fin n, suppVec c i * w i = 0

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = 4 →
    ∀ (n k d m : ℕ) (C : Submodule F (Fin n → F)),
      isQuantumLinear C k d →
      (∃ w : Fin n → ZMod 2, inSuppDual C w ∧ hamWt w = m) →
      ∃ (k' d' : ℕ) (C' : Submodule F (Fin (n - m) → F)),
        isQuantumLinear C' k' d' ∧ k - m ≤ k' ∧ d ≤ d'

end Audit.A4037s7
