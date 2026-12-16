import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s10

def allMatchings (m l t : ℕ) : Finset (Finset (Finset (Fin m))) :=
  (Finset.powersetCard l (Finset.univ : Finset (Fin m))).powersetCard t |>.filter
    (fun B => ∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C)

def numMatchings (m l t : ℕ) : ℕ :=
  (allMatchings m l t).card

def etaValue (m l t : ℕ) (G : Finset (Finset (Fin m)))
    (B : Finset (Finset (Fin m))) : ℕ :=
  (B.filter (fun A => A ∈ G)).card

def alphaVal (m l : ℕ) (G : Finset (Finset (Fin m))) : ℚ :=
  (G.card : ℚ) / (Nat.choose m l)

def etaExpectation (m l t : ℕ) (G : Finset (Finset (Fin m))) : ℚ :=
  (G.card : ℚ) * (t : ℚ) / (Nat.choose m l)

def etaTailProb (m l t : ℕ) (G : Finset (Finset (Fin m))) (β : ℚ) : ℚ :=
  ((numMatchings m l t : ℚ)⁻¹) *
    ((allMatchings m l t).filter
      (fun B =>
        |((etaValue m l t G B : ℚ) - etaExpectation m l t G)| ≥ β * (t : ℚ))).card

def claim_1 : Prop :=
  ∀ m l t : ℕ, l * t ≤ m → 0 < t →
    ∀ G : Finset (Finset (Fin m)),
      G ⊆ Finset.powersetCard l (Finset.univ : Finset (Fin m)) →
      etaExpectation m l t G = alphaVal m l G * (t : ℚ) ∧
        ∀ β : ℚ, 0 < β →
          etaTailProb m l t G β ≤
            2 * alphaVal m l G * (1 - alphaVal m l G) /
              (β * β * (t : ℚ))

end Audit.A3526s10
