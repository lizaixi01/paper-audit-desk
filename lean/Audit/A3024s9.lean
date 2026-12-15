import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s9

def ProperColouring {V : Type*} (G : SimpleGraph V) (c : V → Fin 4) : Prop :=
  ∀ v w, G.Adj v w → c v ≠ c w

def FourColourable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 4, ProperColouring G c

def MonochromaticTriple {V : Type*} (T : Finset V) (c : V → Fin 4) : Prop :=
  ∃ k : Fin 4, ∀ v ∈ T, c v = k

def UnitDistanceGraph {V : Type*} (f : V → EuclideanSpace ℝ (Fin 2)) : SimpleGraph V :=
  SimpleGraph.fromRel (fun v w => dist (f v) (f w) = 1)

def MProperty {VM : Type*} (M : SimpleGraph VM) (HM : Finset VM) : Prop :=
  ¬ ∃ c : VM → Fin 4, ProperColouring M c ∧ MonochromaticTriple HM c

def LProperty {VL : Type*} (L : SimpleGraph VL) (Hs : VL → Finset VL) : Prop :=
  ∀ c : VL → Fin 4, ProperColouring L c → ∃ v, MonochromaticTriple (Hs v) c

def claim_1 : Prop :=
  ∀ (VM VL : Type*) (M : SimpleGraph VM) (L : SimpleGraph VL)
    (HM : Finset VM) (Hs : VL → Finset VL)
    (iM : VM → EuclideanSpace ℝ (Fin 2))
    (iL : VL → EuclideanSpace ℝ (Fin 2)),
    Function.Injective iM → Function.Injective iL →
    M = UnitDistanceGraph iM → L = UnitDistanceGraph iL →
    MProperty M HM → LProperty L Hs →
    ∃ (VN : Type*) (N : SimpleGraph VN)
      (iN : VN → EuclideanSpace ℝ (Fin 2))
      (φ : Fin 52 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (σ : Fin 52 → VM → VN),
      Function.Injective iN ∧
      N = UnitDistanceGraph iN ∧
      (∀ j, Function.Bijective (φ j)) ∧
      (∀ j x y, dist (φ j x) (φ j y) = dist x y) ∧
      (∀ j v, iN (σ j v) = φ j (iM v)) ∧
      (∀ w, ∃ j v, σ j v = w) ∧
      (∀ j v w, M.Adj v w ↔ N.Adj (σ j v) (σ j w)) ∧
      ¬ FourColourable N

end Audit.A3024s9
