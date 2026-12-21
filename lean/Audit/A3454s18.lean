import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s18

def stdGen {F : Type} [Field F] {n k : ℕ}
    (P : Matrix (Fin k) (Fin (n - k)) F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j =>
    if h : j.val < k then
      if i.val = j.val then 1 else 0
    else
      P i ⟨j.val - k, by have := j.isLt; omega⟩

def rowCode {F : Type} [Field F] {n k : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i : Fin k => fun j : Fin n => G i j)

def hasMinDist {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (C = ⊥ → d = n + 1) ∧
  (∀ c ∈ C, c ≠ 0 → ∃ S : Finset (Fin n), d ≤ S.card ∧ ∀ i ∈ S, c i ≠ 0) ∧
  (C ≠ ⊥ → ∃ c ∈ C, c ≠ 0 ∧ ∃ S : Finset (Fin n), S.card = d ∧ ∀ i, c i ≠ 0 ↔ i ∈ S)

def isHermitianSO {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (∑ j : Fin n, x j * (y j) ^ q) = 0

def isHermitianLCD {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, (∑ j : Fin n, x j * (y j) ^ q) = 0) → x = 0

def claim_1 : Prop :=
  ∀ (q n k d : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q ^ 2 →
    k ≤ n →
    ∀ (P : Matrix (Fin k) (Fin (n - k)) F) (γ : F),
      orderOf γ = q ^ 2 - 1 →
      Module.finrank F (rowCode (stdGen P)) = k →
      hasMinDist (rowCode (stdGen P)) d →
      isHermitianSO q (rowCode (stdGen P)) →
      ∀ α : F,
        α ≠ 0 →
        (∀ i : ℕ, i ≤ q → α ≠ γ ^ ((q - 1) * i)) →
        Module.finrank F (rowCode (stdGen (α • P))) = k ∧
        hasMinDist (rowCode (stdGen (α • P))) d ∧
        isHermitianLCD q (rowCode (stdGen (α • P)))

end Audit.A3454s18
