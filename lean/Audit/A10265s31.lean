import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s31

def inputCorr (P N : ℕ) (x : Fin P → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ∑ μ : Fin P, x μ i * x μ j

def inputOutputCorr (P Nin Nout : ℕ)
    (x : Fin P → Fin Nin → ℝ) (y : Fin P → Fin Nout → ℝ) :
    Matrix (Fin Nout) (Fin Nin) ℝ :=
  fun i j => ∑ μ : Fin P, y μ i * x μ j

def pcaDecomp (N : ℕ) (Sigma : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (Q : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ),
    Q.transpose * Q = 1 ∧
    (∀ j : Fin N, 0 ≤ d j) ∧
    (∀ (j : Fin N) (i : Fin N),
      Matrix.mulVec Sigma (fun k : Fin N => Q k j) i = d j * Q i j) ∧
    Q * Matrix.diagonal d * Q.transpose = Sigma

def claim_1 : Prop :=
  ∀ (P N Nhidden : ℕ),
    0 < P →
    0 < N →
    0 < Nhidden →
    Nhidden = N →
    ∀ (x y : Fin P → Fin N → ℝ),
      y = x →
      let si := inputCorr P N x
      let sio_pre := inputOutputCorr P N N x y
      sio_pre = si ∧ pcaDecomp N si

end Audit.A10265s31
