import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2580s21

open scoped BigOperators

noncomputable def applyShiftedDerivatives {m : ℕ}
    (p : MvPolynomial (Option (Fin m)) ℂ) : MvPolynomial (Option (Fin m)) ℂ :=
  (List.ofFn (fun i : Fin m => i)).foldl (fun q i => q - MvPolynomial.pderiv (some i) q) p

noncomputable def applyDerivatives {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  (List.ofFn (fun i : Fin m => i)).foldl (fun q i => q - MvPolynomial.pderiv i q) p

noncomputable def mixedCharacteristic {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Polynomial ℂ :=
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin m)) ℂ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) +
      ∑ k, MvPolynomial.X (some k) * MvPolynomial.C (A k i j)
  let atZero : Option (Fin m) → Polynomial ℂ := fun i =>
    match i with
    | none => Polynomial.X
    | some _ => 0
  MvPolynomial.eval₂ Polynomial.C atZero (applyShiftedDerivatives B.det)

noncomputable def diagonalDeterminant {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    Polynomial ℂ :=
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℂ) := fun i j =>
    ∑ k, MvPolynomial.X k * MvPolynomial.C (A k i j)
  MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (applyDerivatives B.det)

def hermitianNonnegative {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  M.IsHermitian ∧ ∀ z : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (z i) * M i j * z j).re

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ),
    (∀ i, hermitianNonnegative (A i)) →
    (∑ i, A i) = 1 →
    mixedCharacteristic A = diagonalDeterminant A

end Audit.A2580s21
