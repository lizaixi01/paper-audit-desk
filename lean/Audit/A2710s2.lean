import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s2

open Finset

noncomputable def infNormVec {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ⨆ i, |v i|

noncomputable def infNormMat {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  ⨆ i, ⨆ j, |C i j|

noncomputable def KLvec {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def innerMat {n : ℕ} (C X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * X i j

noncomputable def rowSum {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X i j

noncomputable def colSum {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, X i j

noncomputable def fUOT {n : ℕ} (A Bvec : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (tau : ℝ)
    (X : Fin n → Fin n → ℝ) : ℝ :=
  innerMat C X + tau * KLvec (rowSum X) A + tau * KLvec (colSum X) Bvec

noncomputable def epsApproxPlan {n : ℕ} (A Bvec : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (tau eps : ℝ)
    (X Xhat : Fin n → Fin n → ℝ) : Prop :=
  innerMat C X + tau * KLvec (rowSum X) A + tau * KLvec (colSum X) Bvec ≤
    innerMat C Xhat + tau * KLvec (rowSum Xhat) A + KLvec (colSum Xhat) Bvec + eps

noncomputable def massA {n : ℕ} (A : Fin n → ℝ) : ℝ :=
  ∑ i, A i

noncomputable def massB {n : ℕ} (Bvec : Fin n → ℝ) : ℝ :=
  ∑ j, Bvec j

noncomputable def quantityS (n : ℕ) (alpha beta : ℝ) : ℝ :=
  (1 / 2) * (alpha + beta) + 1 / 2 + 1 / (4 * Real.log (n : ℝ))

noncomputable def quantityT (n : ℕ) (alpha beta : ℝ) : ℝ :=
  ((alpha + beta) / 2) * (Real.log ((alpha + beta) / 2) + 2 * Real.log (n : ℝ) - 1) +
    Real.log (n : ℝ) + 5 / 2

noncomputable def quantityU (n : ℕ) (alpha beta tau eps : ℝ) : ℝ :=
  max (quantityS n alpha beta + quantityT n alpha beta)
    (max (2 * eps)
      (max (4 * eps * Real.log (n : ℝ) / tau)
        (4 * eps * (alpha + beta) * Real.log (n : ℝ) / tau)))

noncomputable def quantityR {n : ℕ} (A Bvec : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (eta : ℝ) : ℝ :=
  max (infNormVec (fun i => Real.log (A i))) (infNormVec (fun i => Real.log (Bvec i))) +
    max (Real.log (n : ℝ)) ((1 / eta) * infNormMat C - Real.log (n : ℝ))

noncomputable def Bmat {n : ℕ} (eta : ℝ) (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => Real.exp ((u i + v j - C i j) / eta)

noncomputable def sinkhornUV {n : ℕ} (A Bvec : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (eta tau : ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (fun _ => 0, fun _ => 0)
  | k + 1 =>
      let p := sinkhornUV A Bvec C eta tau k
      let uk := p.1
      let vk := p.2
      let Bk := Bmat eta C uk vk
      let ak := rowSum Bk
      let bk := colSum Bk
      if Even k then
        (fun i => ((uk i) / eta + Real.log (A i) - Real.log (ak i)) * (eta * tau / (eta + tau)), vk)
      else
        (uk, fun j => ((vk j) / eta + Real.log (Bvec j) - Real.log (bk j)) * (eta * tau / (eta + tau)))

noncomputable def sinkhornX {n : ℕ} (A Bvec : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (eta tau : ℝ) (k : ℕ) :
    Fin n → Fin n → ℝ :=
  Bmat eta C (sinkhornUV A Bvec C eta tau k).1 (sinkhornUV A Bvec C eta tau k).2

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (A Bvec : Fin n → ℝ), (∀ i, 0 < A i) → (∀ i, 0 < Bvec i) →
      ∀ (C : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ C i j) →
        ∀ (tau eps : ℝ), 0 < tau → 0 < eps →
          0 < massA A → 0 < massB Bvec →
            ∀ (k : ℕ),
              (k : ℝ) ≥ 1 + (tau * quantityU n (massA A) (massB Bvec) tau eps / eps + 1) *
                (Real.log (8 * (eps / quantityU n (massA A) (massB Bvec) tau eps) *
                    quantityR A Bvec C (eps / quantityU n (massA A) (massB Bvec) tau eps)) +
                  Real.log (tau * (tau + 1)) +
                  3 * Real.log (quantityU n (massA A) (massB Bvec) tau eps / eps)) →
                ∀ (Xhat : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ Xhat i j) →
                  (∀ X : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ X i j) →
                    fUOT A Bvec C tau Xhat ≤ fUOT A Bvec C tau X) →
                  epsApproxPlan A Bvec C tau eps
                    (sinkhornX A Bvec C (eps / quantityU n (massA A) (massB Bvec) tau eps) tau k)
                    Xhat

end Audit.A2710s2
