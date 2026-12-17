import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s5

open Classical

noncomputable def trace1m (p m : ℕ) {F : Type} [Field F] [Algebra (ZMod p) F] (x : F) : ZMod p :=
  if h : ∃ c : ZMod p, algebraMap (ZMod p) F c = ∑ i ∈ Finset.range m, x ^ (p ^ i) then
    Classical.choose h
  else 0

def IsQuadraticForm (p m : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) : Prop :=
  ∃ (e : F ≃ₗ[ZMod p] (Fin m → ZMod p)) (a : Fin m → Fin m → ZMod p),
    ∀ x : F, Q x = ∑ i : Fin m, ∑ j : Fin m, if i ≤ j then a i j * e x i * e x j else 0

noncomputable def walshTransform (p m : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (f : F → ZMod p) (lam : F) : ℂ :=
  ∑ x : F,
    (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) ^
      ZMod.val (f x - trace1m p m (lam * x))

def IsBentFunction (p m : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (f : F → ZMod p) : Prop :=
  ∀ lam : F, ‖walshTransform p m f lam‖ = (p : ℝ) ^ ((m : ℝ) / 2)

noncomputable def hammingWeight {n : ℕ} {α : Type} [Zero α] (c : Fin n → α) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] [NeZero p], Odd p → 0 < m → Odd m →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
      Fintype.card F = p ^ m →
      ∀ (Q : F → ZMod p), IsQuadraticForm p m Q → IsBentFunction p m Q →
        let D_Q : Finset F := Finset.univ.filter (fun x => x ≠ 0 ∧ Q x = 0)
        ∀ (n : ℕ) (d : Fin n → F),
          Function.Injective d →
          (∀ x : F, x ∈ D_Q ↔ ∃ i : Fin n, d i = x) →
          let C_set : Set (Fin n → ZMod p) :=
            {c | ∃ b : F, c = fun i => trace1m p m (b * d i)}
          let A : ℕ → ℕ := fun w =>
            (Finset.univ.filter (fun c : Fin n → ZMod p => c ∈ C_set ∧ hammingWeight c = w)).card
          n = p ^ (m - 1) - 1 ∧
          (∃ C : Submodule (ZMod p) (Fin n → ZMod p),
            (C : Set (Fin n → ZMod p)) = C_set ∧ Module.finrank (ZMod p) C = m) ∧
          ((Finset.Icc 1 n).filter (fun i => A i ≠ 0)).card = 3 ∧
          (let w1 : ℚ := ((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) - (p : ℚ) ^ (((m : ℤ) - 3) / 2))
           let a1 : ℚ := (((p : ℚ) - 1) / 2) * ((p : ℚ) ^ ((m : ℤ) - 1) + (p : ℚ) ^ (((m : ℤ) - 1) / 2))
           let w2 : ℚ := ((p : ℚ) - 1) * (p : ℚ) ^ ((m : ℤ) - 2)
           let a2 : ℚ := (p : ℚ) ^ ((m : ℤ) - 1) - 1
           let w3 : ℚ := ((p : ℚ) - 1) * ((p : ℚ) ^ ((m : ℤ) - 2) + (p : ℚ) ^ (((m : ℤ) - 3) / 2))
           let a3 : ℚ := (((p : ℚ) - 1) / 2) * ((p : ℚ) ^ ((m : ℤ) - 1) - (p : ℚ) ^ (((m : ℤ) - 1) / 2))
           ∃ (nw1 nw2 nw3 : ℕ),
             (nw1 : ℚ) = w1 ∧ (nw2 : ℚ) = w2 ∧ (nw3 : ℚ) = w3 ∧
             (A 0 : ℚ) = 1 ∧ (A nw1 : ℚ) = a1 ∧ (A nw2 : ℚ) = a2 ∧ (A nw3 : ℚ) = a3 ∧
             (∀ w : ℕ, w ≠ 0 → w ≠ nw1 → w ≠ nw2 → w ≠ nw3 → A w = 0))

end Audit.A3140s5
