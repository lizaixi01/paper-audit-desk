import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s11

noncomputable def degG {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) : Nat :=
  Nat.card {v // G.Adj u v}

noncomputable def maxDeg {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  Finset.univ.sup (degG G)

noncomputable def minDeg {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  if h : (Finset.univ.image (degG G)).Nonempty then
    (Finset.univ.image (degG G)).min' h
  else
    0

noncomputable def sizeG {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  Nat.card G.edgeSet

noncomputable def kNum {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  (Finset.univ.filter (fun u => degG G u = maxDeg G)).card

def claim_1 : Prop :=
  ∀ n : Nat, 4 ≤ n →
    ∀ G : SimpleGraph (Fin n),
      maxDeg G ≠ minDeg G →
      maxDeg G - minDeg G = 1 →
      (2 * (sizeG G : ℝ) / (n : ℝ) =
        (minDeg G : ℝ) + (kNum G : ℝ) / (n : ℝ)) ∧
      ((1 / (n : ℝ)) *
        ∑ u : Fin n, ((degG G u : ℝ) - 2 * (sizeG G : ℝ) / (n : ℝ)) ^ 2 =
        ((n : ℝ) - (kNum G : ℝ)) / (n : ℝ) * ((kNum G : ℝ) / (n : ℝ)) ^ 2 +
        (kNum G : ℝ) / (n : ℝ) * (((n : ℝ) - (kNum G : ℝ)) / (n : ℝ)) ^ 2) ∧
      ((1 / (n : ℝ)) *
        ∑ u : Fin n, ((degG G u : ℝ) - 2 * (sizeG G : ℝ) / (n : ℝ)) ^ 2 =
        (kNum G : ℝ) * ((n : ℝ) - (kNum G : ℝ)) / (n : ℝ) ^ 2)

end Audit.A3835s11
