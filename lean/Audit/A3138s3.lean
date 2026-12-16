import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s3

noncomputable def modPoly (p D : ℕ) (P : MvPolynomial (Fin D) ℤ) : MvPolynomial (Fin D) (ZMod p) :=
  P.map (Int.castRingHom (ZMod p))

noncomputable def evalMod (p D : ℕ) (P : MvPolynomial (Fin D) ℤ) (x : Fin D → Fin p) : ZMod p :=
  MvPolynomial.eval (fun i => (((x i).val : ℕ) : ZMod p)) (modPoly p D P)

noncomputable def cpVal (p D J : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) (S : Finset (Fin J)) : ℝ :=
  ((p : ℝ) ^ D)⁻¹ *
    ∑ x : Fin D → Fin p, ∏ j ∈ S, (if evalMod p D (P j) x = 0 then (1 : ℝ) else 0)

noncomputable def cbarVal (p D J : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) : ℝ :=
  ((p : ℝ) ^ D)⁻¹ *
    ∑ x : Fin D → Fin p, ∏ j ∈ Finset.univ, (if evalMod p D (P j) x = 0 then (0 : ℝ) else 1)

noncomputable def isTerrible (p D J : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) : Prop :=
  ∃ j, modPoly p D (P j) = 0

noncomputable def coprimePaper {p D : ℕ} (A B : MvPolynomial (Fin D) (ZMod p)) : Prop :=
  ¬ ∃ q : MvPolynomial (Fin D) (ZMod p), Irreducible q ∧ q ∣ A ∧ q ∣ B

noncomputable def linearCoord (p D : ℕ) (P : MvPolynomial (Fin D) ℤ) : Prop :=
  ∃ (i : Fin D) (A B : MvPolynomial (Fin D) (ZMod p)),
    modPoly p D P = A * MvPolynomial.X i + B ∧
    i ∉ MvPolynomial.vars A ∧ i ∉ MvPolynomial.vars B ∧
    A ≠ 0 ∧ coprimePaper A B

noncomputable def isGood (p D J : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) : Prop :=
  (∀ i j : Fin J, i ≠ j → coprimePaper (modPoly p D (P i)) (modPoly p D (P j))) ∧
  ∀ j : Fin J, linearCoord p D (P j)

def claim_1 : Prop :=
  ∀ (d D J : ℕ),
    ∃ Cb Cc Cd Cf : ℝ,
      0 ≤ Cb ∧ 0 ≤ Cc ∧ 0 ≤ Cd ∧ 0 ≤ Cf ∧
      ∀ (P : Fin J → MvPolynomial (Fin D) ℤ),
        (∀ j, (P j).totalDegree ≤ d) →
        ∀ (p : ℕ), Nat.Prime p →
        ∀ (S : Finset (Fin J)),
          (S.card = 0 → cpVal p D J P S = 1) ∧
          (1 ≤ S.card → ¬ isTerrible p D J P → |cpVal p D J P S| ≤ Cb * (1 / (p : ℝ))) ∧
          (S.card = 1 → isGood p D J P → |cpVal p D J P S - 1 / (p : ℝ)| ≤ Cc * (1 / (p : ℝ) ^ 2)) ∧
          (1 < S.card → isGood p D J P → |cpVal p D J P S| ≤ Cd * (1 / (p : ℝ) ^ 2)) ∧
          (isTerrible p D J P → cbarVal p D J P = 0) ∧
          (¬ isTerrible p D J P → |cbarVal p D J P - 1| ≤ Cf * (1 / (p : ℝ)))

end Audit.A3138s3
