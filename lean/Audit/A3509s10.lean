import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3509s10

noncomputable def binaryDigit (i j : ℕ) : ℕ := (i / 2 ^ j) % 2

noncomputable def fieldOmega {F : Type*} [Field F] (r : ℕ) (v : Fin r → F) (i : ℕ) : F :=
  ∑ j : Fin r, (binaryDigit i j.val : F) * v j

noncomputable def vanishingW {F : Type*} [Field F] (r : ℕ) (v : Fin r → F) (j : ℕ) :
    Polynomial F :=
  ∏ k ∈ Finset.range (2 ^ j),
    (Polynomial.X + Polynomial.C (fieldOmega r v k))

noncomputable def normalizedW {F : Type*} [Field F] (r : ℕ) (v : Fin r → F) (j : ℕ) :
    Polynomial F :=
  Polynomial.C ((Polynomial.eval (fieldOmega r v (2 ^ j)) (vanishingW r v j))⁻¹) *
    vanishingW r v j

noncomputable def basisX {F : Type*} [Field F] (r : ℕ) (v : Fin r → F) (i : ℕ) :
    Polynomial F :=
  ∏ j ∈ Finset.range r, normalizedW r v j ^ binaryDigit i j

noncomputable def supportI (r i : ℕ) : Finset ℕ :=
  (Finset.range r).filter (fun j => binaryDigit i j = 1)

noncomputable def WprimeConst {F : Type*} [Field F] (r : ℕ) (v : Fin r → F) (l : ℕ) : F :=
  (∏ k ∈ Finset.Ico 1 (2 ^ l), fieldOmega r v k) *
    (Polynomial.eval (fieldOmega r v (2 ^ l)) (vanishingW r v l))⁻¹

noncomputable def firstSum26 {F : Type*} [Field F] (r : ℕ) (v : Fin r → F) (i : ℕ) :
    Polynomial F :=
  ∑ l ∈ Finset.range r,
    Polynomial.C (binaryDigit i l : F) *
      (Polynomial.C
          ((Polynomial.eval (fieldOmega r v (2 ^ l)) (vanishingW r v l))⁻¹) *
        Polynomial.derivative (vanishingW r v l)) *
      ∏ j ∈ (Finset.range r).erase l, normalizedW r v j ^ binaryDigit i j

noncomputable def secondSum26 {F : Type*} [Field F] (r : ℕ) (v : Fin r → F) (i : ℕ) :
    Polynomial F :=
  ∑ l ∈ supportI r i, Polynomial.C (WprimeConst r v l) * basisX r v (i - 2 ^ l)

def claim_1 : Prop :=
  ∀ (r : ℕ) (F : Type*) [Field F] [CharP F 2] [Fintype F],
    Fintype.card F = 2 ^ r →
    ∀ v : Fin r → F,
      1 ≤ r →
      Function.Bijective (fun i : Fin (2 ^ r) => fieldOmega r v i.val) →
      ∀ i : ℕ, i < 2 ^ r →
        basisX r v i = firstSum26 r v i ∧ firstSum26 r v i = secondSum26 r v i

end Audit.A3509s10
