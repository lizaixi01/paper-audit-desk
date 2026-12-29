import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s3

noncomputable def networkOutput
    (N1 N2 N3 : Nat)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (x : Matrix (Fin N1) (Fin 1) Real) :
    Matrix (Fin N3) (Fin 1) Real :=
  W32 * W21 * x

noncomputable def squaredNorm
    (N : Nat)
    (v : Matrix (Fin N) (Fin 1) Real) : Real :=
  Finset.sum (Finset.univ : Finset (Fin N)) (fun i => (v i 0) ^ 2)

noncomputable def batchLoss
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real) : Real :=
  Finset.sum (Finset.univ : Finset (Fin P)) (fun mu =>
    squaredNorm N3 (Y mu - networkOutput N1 N2 N3 W21 W32 (X mu)))

noncomputable def perturb
    (M N : Nat)
    (A : Matrix (Fin M) (Fin N) Real)
    (i : Fin M) (j : Fin N) (t : Real) :
    Matrix (Fin M) (Fin N) Real :=
  Matrix.of (fun r c =>
    A r c + (if (r = i ∧ c = j) then t else 0))

noncomputable def partialW21
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (i : Fin N2) (j : Fin N1) : Real :=
  deriv (fun t : Real =>
    batchLoss N1 N2 N3 P X Y (perturb N2 N1 W21 i j t) W32) (0 : Real)

noncomputable def partialW32
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (i : Fin N3) (j : Fin N2) : Real :=
  deriv (fun t : Real =>
    batchLoss N1 N2 N3 P X Y W21 (perturb N3 N2 W32 i j t)) (0 : Real)

noncomputable def gradW21
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real) :
    Matrix (Fin N2) (Fin N1) Real :=
  Matrix.of (fun i j => partialW21 N1 N2 N3 P X Y W21 W32 i j)

noncomputable def gradW32
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real) :
    Matrix (Fin N3) (Fin N2) Real :=
  Matrix.of (fun i j => partialW32 N1 N2 N3 P X Y W21 W32 i j)

noncomputable def batchUpdateW21
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (lr : Real) : Matrix (Fin N2) (Fin N1) Real :=
  (- (lr / 2)) • gradW21 N1 N2 N3 P X Y W21 W32

noncomputable def batchUpdateW32
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (lr : Real) : Matrix (Fin N3) (Fin N2) Real :=
  (- (lr / 2)) • gradW32 N1 N2 N3 P X Y W21 W32

noncomputable def errorOuter
    (N1 N2 N3 : Nat)
    (x : Matrix (Fin N1) (Fin 1) Real)
    (y : Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real) :
    Matrix (Fin N3) (Fin N1) Real :=
  y * Matrix.transpose x -
    networkOutput N1 N2 N3 W21 W32 x * Matrix.transpose x

noncomputable def printedUpdateW21
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (lr : Real) : Matrix (Fin N2) (Fin N1) Real :=
  lr • (Finset.sum (Finset.univ : Finset (Fin P)) (fun mu =>
    Matrix.transpose W32 *
      errorOuter N1 N2 N3 (X mu) (Y mu) W21 W32))

noncomputable def printedUpdateW32
    (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (lr : Real) : Matrix (Fin N3) (Fin N2) Real :=
  lr • (Finset.sum (Finset.univ : Finset (Fin P)) (fun mu =>
    errorOuter N1 N2 N3 (X mu) (Y mu) W21 W32 *
      Matrix.transpose W21))

def claim_1 : Prop :=
  ∀ (N1 N2 N3 P : Nat)
    (X : Fin P → Matrix (Fin N1) (Fin 1) Real)
    (Y : Fin P → Matrix (Fin N3) (Fin 1) Real)
    (W21 : Matrix (Fin N2) (Fin N1) Real)
    (W32 : Matrix (Fin N3) (Fin N2) Real)
    (lr : Real),
    batchUpdateW21 N1 N2 N3 P X Y W21 W32 lr =
      printedUpdateW21 N1 N2 N3 P X Y W21 W32 lr ∧
    batchUpdateW32 N1 N2 N3 P X Y W21 W32 lr =
      printedUpdateW32 N1 N2 N3 P X Y W21 W32 lr

end Audit.A10265s3
