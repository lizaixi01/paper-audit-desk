import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4197s11

/-- 把字向量看成次数小于 n 的多项式。 -/
noncomputable def wordPoly {p n : ℕ} (x : Fin n → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)

/-- 由生成多项式定义的循环码，长度为 3p。 -/
def Ccode (p : ℕ) (ω : ZMod p) (r1 r2 r3 : ℕ) : Set (Fin (3 * p) → ZMod p) :=
  { x | ((Polynomial.X - Polynomial.C 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2 *
      (Polynomial.X - Polynomial.C (ω ^ 2)) ^ r3) ∣ wordPoly x }

/-- 符号对距离。 -/
def pairDist {p n : ℕ} (x y : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    (x i, x (finRotate n i)) ≠ (y i, y (finRotate n i)))).card

/-- 码的最小符号对距离。 -/
noncomputable def minPairDist {p n : ℕ} (S : Set (Fin n → ZMod p)) : ℕ :=
  sInf { d : ℕ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ pairDist x y = d }

/-- 命题：当 3 ≤ r2 + r3 ≤ 6 时，C_{3r2r3} 的最小距离为 d_p = 8。 -/
def claim_1 : Prop :=
  ∀ (p : ℕ), p.Prime → p % 3 = 1 →
    ∀ (ω : ZMod p), IsPrimitiveRoot ω 3 →
      ∀ r2 r3 : ℕ, 3 ≤ r2 + r3 → r2 + r3 ≤ 6 →
        minPairDist (Ccode p ω 3 r2 r3) = 8

end Audit.A4197s11
