import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s108

private noncomputable def hamWt {α : Type} [Zero α] [DecidableEq α] {n : ℕ}
    (v : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

private noncomputable def traceInner {F : Type} [Field F] {n : ℕ}
    (u v : Fin n → F) : F :=
  let s : F := ∑ i : Fin n, u i * (v i) ^ 2
  s + s ^ 2

private noncomputable def isGottesmanCode {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (G : AddSubgroup (Fin (2 ^ m) → F)) : Prop :=
  Nat.card G = 2 ^ (m + 2) ∧
  (∀ u ∈ G, ∀ v ∈ G, traceInner u v = 0) ∧
  (∀ c ∈ G, c ≠ 0 → hamWt c = 2 ^ m ∨ hamWt c = 3 * 2 ^ (m - 2)) ∧
  (∀ a : F, (fun _ : Fin (2 ^ m) => a) ∈ G)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = 4 →
    ∀ (m : ℕ), 3 ≤ m →
    ∀ (G : AddSubgroup (Fin (2 ^ m) → F)),
      isGottesmanCode m G →
      let W : Set (Fin (2 ^ m) → F) := { v | v ∈ G ∧ hamWt v = 2 ^ m }
      Nat.card (AddSubgroup.closure W) = 2 ^ 2

end Audit.A4037s108
