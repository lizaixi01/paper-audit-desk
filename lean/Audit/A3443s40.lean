import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s40

noncomputable def claim_1 : Prop :=
  let q : ℕ := 2 ^ 2
  let t : ℕ := 3
  let ell : ℕ := 3
  let m : ℕ := 3 ^ 2
  let N : ℕ := (q ^ m - 1) / t ^ 2
  let r : ℕ := q ^ m
  let n : ℕ := t ^ 2
  orderOf (ZMod.unitOfCoprime q (by decide : Nat.Coprime q (t ^ ell))) = 3 ^ 2 ∧
  n = 9 ∧
  ∀ (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = r)
    (E : Type) [Field E] [Fintype E] (hE : Fintype.card E = q) [Algebra E F],
    ∀ (α : F) (hα : IsPrimitiveRoot α (r - 1)),
    let θ : F := α ^ N
    let wt : (Fin n → E) → ℕ :=
      fun c => {i : Fin n | c i ≠ 0}.ncard
    let C : Set (Fin n → E) :=
      {c | ∃ β : F, ∀ i : Fin n, c i = Algebra.trace E F (β * θ ^ (i : ℕ))}
    (∃ S : Submodule E (Fin n → E), (↑S : Set (Fin n → E)) = C ∧ Module.finrank E S = 3) ∧
    (∀ c ∈ C, (fun i : Fin n => c (i + 1)) ∈ C) ∧
    (∀ c ∈ C, c ≠ 0 → 3 ≤ wt c) ∧
    (∃ c ∈ C, c ≠ 0 ∧ wt c = 3) ∧
    (∀ i : ℕ, {c : {c // c ∈ C} | wt c.1 = i}.ncard =
      (match i with
        | 0 => 1
        | 3 => 9
        | 6 => 27
        | 9 => 27
        | _ => 0))

end Audit.A3443s40
