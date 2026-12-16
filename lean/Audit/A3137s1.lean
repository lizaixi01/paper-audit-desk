import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s1

def claim_1 : Prop :=
  ∀ (q m n k r : ℕ)
    (Fq : Type) (_ : Field Fq) (_ : Fintype Fq)
    (Fqm : Type) (_ : Field Fqm) (_ : Fintype Fqm) (_ : Algebra Fq Fqm)
    (α : Fqm)
    (H : Matrix (Fin (n - k - 1)) (Fin n) Fqm)
    (S : Matrix (Fin m) (Fin r) Fq)
    (C : Matrix (Fin r) (Fin n) Fq),
    Fintype.card Fq = q →
    Module.finrank Fq Fqm = m →
    LinearIndependent Fq (fun i : Fin m => α ^ (i : ℕ)) →
    (∀ j : Fin (n - k - 1),
      ∑ i : Fin m, α ^ (i : ℕ) *
        (∑ a : Fin r, (algebraMap Fq Fqm (S i a)) *
          (∑ b : Fin n, (algebraMap Fq Fqm (C a b)) * H j b)) = 0) →
    ∀ (J : Finset (Fin (n - k - 1))) (hJ : J.card = r),
      Matrix.det
        (Matrix.submatrix
          (C.map (algebraMap Fq Fqm) * H.transpose)
          id (fun i => ((J.equivFinOfCardEq hJ).symm i : Fin (n - k - 1)))) = 0

end Audit.A3137s1
