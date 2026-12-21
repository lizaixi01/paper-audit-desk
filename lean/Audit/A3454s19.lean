import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s19

def hammingWeight {F : Type} [Field F] [DecidableEq F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).card

def hasMinDist {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingWeight c) ∧
  ((C = ⊥ ∧ d = n + 1) ∨ (C ≠ ⊥ ∧ ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = d))

def isHermitianLCD {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ∈ C → (∀ c ∈ C, ∑ i : Fin n, c i * (v i) ^ q = 0) → v = 0

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (q n k : ℕ),
    IsPrimePow q →
    Fintype.card F = q ^ 2 →
    k + 2 ≤ q →
    k ≤ n →
    n ≤ q + 1 →
    (∃ C : Submodule F (Fin n → F),
      Module.finrank F C = k ∧ hasMinDist C (n - k + 1) ∧ isHermitianLCD q C) ∧
    (∃ D : Submodule F (Fin n → F),
      Module.finrank F D = n - k ∧ hasMinDist D (k + 1) ∧ isHermitianLCD q D)

end Audit.A3454s19
