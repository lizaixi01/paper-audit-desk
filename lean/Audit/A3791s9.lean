import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s9

def PrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def HammingWeight {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def LinearCode (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ)
    (G : Fin n → Fin k → F) : Prop :=
  Function.Injective
      (fun x : Fin k → F => fun i => ∑ j, G i j * x j) ∧
    (∀ x : Fin k → F, x ≠ 0 →
      d ≤ HammingWeight (fun i => ∑ j, G i j * x j)) ∧
    ∃ x : Fin k → F, x ≠ 0 ∧
      HammingWeight (fun i => ∑ j, G i j * x j) = d

def CodeLocality (F : Type*) [Field F] {n k : ℕ}
    (G : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∀ i : Fin n,
    ∃ R : Finset (Fin n),
      R.card ≤ r ∧ i ∉ R ∧
      ∃ coeffs : Fin n → F,
        (∀ j ∈ R, coeffs j ≠ 0) ∧
        G i = ∑ j ∈ R, coeffs j • G j

def claim_1 : Prop :=
  ∀ q n k d r : ℕ,
    PrimePower q →
    2 < d →
    d < r + 3 →
    r ∣ k →
    n = k + k / r + d - 2 →
    ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
      (G : Fin n → Fin k → F),
      Fintype.card F = q →
      LinearCode F n k d G →
      CodeLocality F G r →
      False

end Audit.A3791s9
