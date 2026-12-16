import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s15

def blockGen {F : Type} [Field F] {k n : ℕ} (_hkn : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j =>
    if h : j.val < k then
      if i.val = j.val then 1 else 0
    else
      P i ⟨j.val - k, by omega⟩

def linearCodeOfGen {F : Type} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range G.row)

def HasMinDist {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
  (C ≠ ⊥ → ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d)

def IsLinearCode {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ HasMinDist C d

def IsHermitianLCD {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ b ∈ C, (∀ c ∈ C, (∑ i : Fin n, b i * (c i) ^ q) = 0) → b = 0

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      Fintype.card F = (p ^ m) ^ 2 →
      ∀ (n k d : ℕ) (hkn : k ≤ n) (P : Matrix (Fin k) (Fin (n - k)) F),
        let q := p ^ m
        let C := linearCodeOfGen (blockGen hkn P)
        IsLinearCode C k d →
        ∀ (α : F), α ≠ 0 →
          let Cα := linearCodeOfGen (blockGen hkn (α • P))
          (IsLinearCode Cα k d ∧ IsHermitianLCD q Cα) ↔
            -(1 / (α * α ^ q)) ∉ spectrum F (P * Matrix.transpose (P.map (fun x => x ^ q)))

end Audit.A3454s15
