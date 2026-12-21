import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s30

noncomputable def mixedDisc {d : ℕ} (A : Fin d → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  MvPolynomial.constantCoeff
    ((List.finRange d).foldr (fun i (p : MvPolynomial (Fin d) ℂ) => MvPolynomial.pderiv i p)
      (Matrix.det (Matrix.of fun (r c : Fin d) =>
        ∑ i : Fin d, (MvPolynomial.X i * MvPolynomial.C (A i r c) : MvPolynomial (Fin d) ℂ))))

noncomputable def mixedDiscPad {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  mixedDisc (fun i : Fin d => if h : i.val < k then A ⟨i.val, h⟩ else 1) /
    (Nat.factorial (d - k) : ℂ)

def claim_1 : Prop :=
  ∀ (d : ℕ) (A₁ : Matrix (Fin d) (Fin d) ℂ),
    0 < d →
    mixedDiscPad (fun _ : Fin 1 => A₁) = Matrix.trace A₁

end Audit.A2678s30
