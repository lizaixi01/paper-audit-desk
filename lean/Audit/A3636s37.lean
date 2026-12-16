import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s37

noncomputable def completeIncidence (n : ℕ) :
    Matrix (Fin n) (Fin (Nat.choose n 2)) ℝ :=
  fun i k =>
    if hk : k.val < Nat.choose n 2 then
      let a := k.val / (n - 1)
      let b := k.val % (n - 1) + (if a < k.val / (n - 1) then 0 else 1)
      if i.val = a then 1
      else if i.val = b then -1
      else 0
    else 0

def allPositiveCompleteAdjacency (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else 1

noncomputable def lineSignedAdjacency (n : ℕ) :
    Matrix (Fin (Nat.choose n 2)) (Fin (Nat.choose n 2)) ℝ :=
  2 • (1 : Matrix (Fin (Nat.choose n 2)) (Fin (Nat.choose n 2)) ℝ) -
    (completeIncidence n).transpose * completeIncidence n

noncomputable def lineSignedDegree (n : ℕ) :
    Matrix (Fin (Nat.choose n 2)) (Fin (Nat.choose n 2)) ℝ :=
  Matrix.diagonal fun i => ∑ k, lineSignedAdjacency n i k

noncomputable def lineSignedLaplacian (n : ℕ) :
    Matrix (Fin (Nat.choose n 2)) (Fin (Nat.choose n 2)) ℝ :=
  lineSignedDegree n - lineSignedAdjacency n

noncomputable def spectralRoots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Multiset ℂ :=
  (M.map (fun x : ℝ => (x : ℂ))).charpoly.roots

noncomputable def spectralMultiplicity {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : ℕ :=
  (spectralRoots M).count z

noncomputable def spectralEnergy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((spectralRoots M).map (fun z => ‖z‖)).sum

noncomputable def lineSignedAverageDegree (n : ℕ) : ℝ :=
  2 * ((n : ℝ) - 2)

noncomputable def lineSignedLaplacianEnergy (n : ℕ) : ℝ :=
  ((spectralRoots (lineSignedLaplacian n)).map
    (fun z => ‖z - (lineSignedAverageDegree n : ℂ)‖)).sum

def claim_1 : Prop :=
  ∀ n : ℕ,
    spectralMultiplicity (lineSignedAdjacency n) ((3 : ℝ) - n) = n - 1 ∧
    spectralMultiplicity (lineSignedAdjacency n) 2 = Nat.choose (n - 1) 2 ∧
    (spectralRoots (lineSignedAdjacency n)).card = Nat.choose n 2 ∧
    spectralMultiplicity (lineSignedLaplacian n) ((3 : ℝ) * n - 7) = n - 1 ∧
    spectralMultiplicity (lineSignedLaplacian n) ((2 : ℝ) * n - 6) =
      Nat.choose (n - 1) 2 ∧
    (spectralRoots (lineSignedLaplacian n)).card = Nat.choose n 2 ∧
    spectralEnergy (lineSignedAdjacency n) = ((n : ℝ) - 1) * (2 * n - 5) ∧
    lineSignedLaplacianEnergy n = ((n : ℝ) - 1) * (2 * n - 5)

end Audit.A3636s37
