import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9200

def padPropTrace {F : Type} [Field F] (e : ℕ) (x : F) : F :=
  ∑ i ∈ Finset.range e, x ^ (3 ^ i)

def padPropF1 {F : Type} [Field F] (q ell m : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ x ^ ((q - 1) / (2 * ell ^ m)) = 1

def padPropF2 {F : Type} [Field F] (q ell m : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ x ^ ((q - 1) / (2 * ell ^ m)) ≠ 1 ∧
    x ^ ((q - 1) / ell ^ m) = 1 ∧ x ^ ((q - 1) / (2 * ell ^ (m - 1))) = 1

def padPropF3 {F : Type} [Field F] (q ell m : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ x ^ ((q - 1) / (2 * ell ^ m)) ≠ 1 ∧
    x ^ ((q - 1) / ell ^ m) = 1 ∧ x ^ ((q - 1) / (2 * ell ^ (m - 1))) ≠ 1

def padPropF4 {F : Type} [Field F] (q ell m : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ x ^ ((q - 1) / (2 * ell ^ m)) ≠ 1 ∧
    x ^ ((q - 1) / ell ^ m) ≠ 1 ∧ x ^ ((q - 1) / (2 * ell ^ (m - 1))) = 1 ∧
    x ^ ((q - 1) / ell ^ (m - 1)) = 1

def padPropF5 {F : Type} [Field F] (q ell m : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ x ^ ((q - 1) / (2 * ell ^ m)) ≠ 1 ∧
    x ^ ((q - 1) / ell ^ m) ≠ 1 ∧ x ^ ((q - 1) / (2 * ell ^ (m - 1))) ≠ 1 ∧
    x ^ ((q - 1) / ell ^ (m - 1)) = 1

def padPropF6 {F : Type} [Field F] (q ell m : ℕ) (x : F) : Prop :=
  x ≠ 0 ∧ x ^ ((q - 1) / (2 * ell ^ m)) ≠ 1 ∧
    x ^ ((q - 1) / ell ^ m) ≠ 1 ∧ x ^ ((q - 1) / (2 * ell ^ (m - 1))) ≠ 1 ∧
    x ^ ((q - 1) / ell ^ (m - 1)) ≠ 1

def claim_1 : Prop :=
  ∀ (ell m : ℕ) (F : Type) [Field F] [Fintype F] [CharP F 3],
    Nat.Prime ell → 3 < ell → 0 < m →
    orderOf (3 : ZMod (2 * ell ^ m)) = Nat.totient (2 * ell ^ m) →
    let e := (ell - 1) * ell ^ (m - 1)
    let q := 3 ^ e
    Fintype.card F = q →
    ((ell % 3 = 1) →
      ((∀ x : F, padPropF1 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = 0 ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = 0) ∧
        (∀ x : F, padPropF2 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = 0 ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = 1) ∧
        (∀ x : F, padPropF3 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = 0 ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = 0) ∧
        (∀ x : F, padPropF4 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = -1 ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = -1) ∧
        (∀ x : F, padPropF5 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = -1 ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = 1) ∧
        (∀ x : F, padPropF6 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = 0 ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = 0))) ∧
    ((ell % 3 = 2) →
      ((∀ x : F, padPropF1 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = (-1 : F) ^ (m - 1) ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = (-1 : F) ^ (m - 1)) ∧
        (∀ x : F, padPropF2 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = (-1 : F) ^ (m - 1) ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = 0) ∧
        (∀ x : F, padPropF3 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = (-1 : F) ^ (m - 1) ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = (-1 : F) ^ m) ∧
        (∀ x : F, padPropF4 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = (-1 : F) ^ m ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = (-1 : F) ^ m) ∧
        (∀ x : F, padPropF5 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = (-1 : F) ^ m ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = (-1 : F) ^ (m - 1)) ∧
        (∀ x : F, padPropF6 q ell m x →
          padPropTrace e (x ^ ((q - 1) / ell ^ m)) = 0 ∧
            padPropTrace e (x ^ ((q - 1) / (2 * ell ^ m))) = 0)))

end Audit.A9200
