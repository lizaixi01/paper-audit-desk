import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s37

def adjacencyEnergy (s : Multiset ℝ) : ℝ :=
  (s.map abs).sum

def laplacianEnergy (s : Multiset ℝ) (d : ℝ) : ℝ :=
  (s.map (fun x => |x - d|)).sum

def positiveCompleteLineAdjacencySpectrum (n : ℕ) : Multiset ℝ :=
  Multiset.replicate (n - 1) ((3 : ℝ) - n) +
    Multiset.replicate (n.choose 2) 2

def positiveCompleteLineLaplacianSpectrum (n : ℕ) : Multiset ℝ :=
  Multiset.replicate (n - 1) ((3 : ℝ) * n - 7) +
    Multiset.replicate (n.choose 2) ((2 : ℝ) * n - 6)

def claim_1 : Prop :=
  ∀ n : ℕ,
    adjacencyEnergy (positiveCompleteLineAdjacencySpectrum n) =
      laplacianEnergy (positiveCompleteLineLaplacianSpectrum n)
        ((2 : ℝ) * ((n : ℝ) - 2)) ∧
    adjacencyEnergy (positiveCompleteLineAdjacencySpectrum n) =
      ((n : ℝ) - 1) * ((2 : ℝ) * n - 5)

end Audit.A3636s37
