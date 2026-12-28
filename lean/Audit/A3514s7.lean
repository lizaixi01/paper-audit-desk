import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s7

open Classical
open scoped BigOperators

abbrev TriGraph (n : ℕ) :=
  (Fin n → Fin n → Bool) × ((Fin n → Fin n → Bool) × (Fin n → Fin n → Bool))

def partA : Fin 3 := 0
def partB : Fin 3 := 1
def partC : Fin 3 := 2

def matrixCount (n : ℕ) (M : Fin n → Fin n → Bool) : ℕ :=
  ∑ x : Fin n, ∑ y : Fin n, if M x y then (1 : ℕ) else 0

def edgeCount (n : ℕ) (G : TriGraph n) : ℕ :=
  matrixCount n G.1 + matrixCount n G.2.1 + matrixCount n G.2.2

noncomputable def graphWeight (n : ℕ) (p : ℝ) (G : TriGraph n) : ℝ :=
  p ^ (edgeCount n G) * (1 - p) ^ (3 * (n ^ 2) - edgeCount n G)

def degree (n : ℕ) (G : TriGraph n) (X : Fin 3) (x : Fin n) : ℕ :=
  if X = partA then
    max (∑ y : Fin n, if G.1 x y then (1 : ℕ) else 0)
        (∑ y : Fin n, if G.2.1 x y then (1 : ℕ) else 0)
  else if X = partB then
    max (∑ y : Fin n, if G.1 y x then (1 : ℕ) else 0)
        (∑ y : Fin n, if G.2.2 x y then (1 : ℕ) else 0)
  else
    max (∑ y : Fin n, if G.2.1 y x then (1 : ℕ) else 0)
        (∑ y : Fin n, if G.2.2 y x then (1 : ℕ) else 0)

noncomputable def vertexCount (n : ℕ) (G : TriGraph n) (X : Fin 3) (K p : ℝ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n =>
    K * (n : ℝ) * p ≤ (degree n G X x : ℝ))).card

noncomputable def eventProb (n : ℕ) (p : ℝ) (X : Fin 3) (K r : ℝ) : ℝ :=
  ∑ G : TriGraph n,
    if (vertexCount n G X K p : ℝ) < r then graphWeight n p G else 0

noncomputable def binomTail (m : ℕ) (α x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    if x ≤ (k : ℝ) then
      (Nat.choose m k : ℝ) * α ^ k * (1 - α) ^ (m - k)
    else 0

noncomputable def IsChernoffConst (eps C : ℝ) : Prop :=
  0 < C ∧
    ∀ (K : ℝ) (m : ℕ) (α : ℝ),
      1 + eps < K → 1 ≤ m → 0 < α → α < 1 →
        binomTail m α (K * (m : ℝ) * α) <
          min (Real.rpow (Real.exp 1 / K) (K * (m : ℝ) * α))
              (Real.exp (-(C * eps ^ 2 * K * (m : ℝ) * α)))

noncomputable def epsOf (δ : ℝ) : ℝ :=
  (0.02 : ℝ) * (δ / 3)

noncomputable def tOf (p : ℝ) : ℝ :=
  Real.log (1 / p)

noncomputable def qK (n : ℕ) (p eps C K : ℝ) : ℝ :=
  min (Real.rpow (Real.exp 1 / K) (K * (n : ℝ) * p))
      (Real.exp (-(C * eps ^ 2 * K * (n : ℝ) * p)))

noncomputable def rK (n : ℕ) (p eps C K : ℝ) : ℝ :=
  if qK n p eps C K > 1 / ((n : ℝ) ^ 2) then
    3 * (n : ℝ) * eps / (K ^ 4)
  else
    eps ^ 2 * (n : ℝ) * p * tOf p / (K * Real.log K)

def claim_1 : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ δ : ℝ, 0 < δ → epsOf δ < ε₀ →
      ∃ C : ℝ, IsChernoffConst (epsOf δ) C ∧
        ∃ T : ℝ, 0 < T ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧
            ∀ n : ℕ, n₀ ≤ n →
              ∀ p : ℝ,
                1 / ((epsOf δ) ^ 3 * (n : ℝ)) < p →
                  p < Real.rpow (1 + δ) (-(1 / 3 : ℝ)) →
                    ∀ K : ℝ, 1 + epsOf δ < K →
                      ∀ X : Fin 3,
                        1 - Real.rpow p (T * (epsOf δ) ^ 4 * (n : ℝ) ^ 2 * p ^ 2)
                          ≤ eventProb n p X K (rK n p (epsOf δ) C K)

end Audit.A3514s7
