import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s32

noncomputable def mixedDet (d : ℕ)
    (A : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin d) (Polynomial ℂ) :=
  Matrix.det (Matrix.of (fun (r c : Fin d) =>
    (if r = c then
      (MvPolynomial.C (Polynomial.X : Polynomial ℂ) :
        MvPolynomial (Fin d) (Polynomial ℂ))
    else 0) +
    Finset.sum (Finset.univ : Finset (Fin d))
      (fun i : Fin d =>
        (MvPolynomial.X i : MvPolynomial (Fin d) (Polynomial ℂ)) *
          (MvPolynomial.C (Polynomial.C (A i r c)) :
            MvPolynomial (Fin d) (Polynomial ℂ)))))

noncomputable def applyBarrierOps (d : ℕ)
    (p : MvPolynomial (Fin d) (Polynomial ℂ)) :
    MvPolynomial (Fin d) (Polynomial ℂ) :=
  List.foldl
    (fun (q : MvPolynomial (Fin d) (Polynomial ℂ)) (i : Fin d) =>
      q - MvPolynomial.pderiv i q)
    p (List.finRange d)

noncomputable def mixedCharacteristicPolynomial (d : ℕ)
    (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval (fun _ : Fin d => (0 : Polynomial ℂ))
    (applyBarrierOps d (mixedDet d A))

noncomputable def matchingPolynomial (d : ℕ)
    (w : Fin d → Fin d → ℂ) : Polynomial ℂ :=
  Finset.sum
    (Finset.filter
      (fun M : Finset (Fin d × Fin d) =>
        (Finset.image (fun e : Fin d × Fin d => e.1) M).card = M.card ∧
        (Finset.image (fun e : Fin d × Fin d => e.2) M).card = M.card)
      (Finset.powerset (Finset.univ : Finset (Fin d × Fin d))))
    (fun M : Finset (Fin d × Fin d) =>
      Polynomial.C (((-1 : ℂ) ^ M.card) *
        Finset.prod M (fun e : Fin d × Fin d => w e.1 e.2)) *
      (Polynomial.X : Polynomial ℂ) ^ (d - M.card))

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Fin d → Matrix (Fin d) (Fin d) ℂ),
    (∀ (i : Fin d) (r c : Fin d), r ≠ c → A i r c = 0) →
      mixedCharacteristicPolynomial d A =
        matchingPolynomial d (fun (i j : Fin d) => A i j j)

end Audit.A2678s32
