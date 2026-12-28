import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s13

open scoped BigOperators

abbrev CubeVertex (n : ℕ) : Type := Fin n → Bool

def hammingDist {n : ℕ} (u v : CubeVertex n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

def CubeAdj {n : ℕ} (u v : CubeVertex n) : Prop := hammingDist u v = 1

def cv1 (b : Bool) : CubeVertex 1 := fun _ => b

def cv2 (b0 b1 : Bool) : CubeVertex 2 := fun i => if i.val = 0 then b0 else b1

def UnorderedPair {α : Type} (u v x y : α) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def va : CubeVertex 2 := cv2 false false

def vb : CubeVertex 2 := cv2 true false

def vc : CubeVertex 2 := cv2 true true

def vd : CubeVertex 2 := cv2 false true

def H0Edge (x y : CubeVertex 2) : Prop := False

def H1Edge (x y : CubeVertex 2) : Prop := UnorderedPair va vb x y

def H2Edge (x y : CubeVertex 2) : Prop :=
  UnorderedPair va vb x y ∨ UnorderedPair vc vd x y

def H3Edge (x y : CubeVertex 2) : Prop :=
  UnorderedPair va vb x y ∨ UnorderedPair vb vc x y

def H4Edge (x y : CubeVertex 2) : Prop :=
  UnorderedPair va vb x y ∨ UnorderedPair vb vc x y ∨ UnorderedPair vc vd x y

def thetaFlag : Fin 1 → CubeVertex 1 := fun _ => cv1 false

def F0Edge (x y : CubeVertex 1) : Prop := False

def F1Edge (x y : CubeVertex 1) : Prop := UnorderedPair (cv1 false) (cv1 true) x y

def PreservesHamming {m n : ℕ} (f : CubeVertex m → CubeVertex n) : Prop :=
  ∀ u v : CubeVertex m, hammingDist (f u) (f v) = hammingDist u v

def DMap (f : CubeVertex 1 → CubeVertex 2) : Finset (Fin 2) :=
  Finset.univ.filter (fun i : Fin 2 => f (cv1 false) i ≠ f (cv1 true) i)

def DTheta (_ : Fin 1 → CubeVertex 2) : Finset (Fin 2) := ∅

noncomputable def FeasibleMaps (θ : Fin 1 → CubeVertex 2) :
    Finset (CubeVertex 1 → CubeVertex 2) := by
  classical
  exact Finset.univ.filter
    (fun f => PreservesHamming f ∧ ∀ k : Fin 1, f (thetaFlag k) = θ k)

def ThetaH : Finset (Fin 1 → CubeVertex 2) := Finset.univ

noncomputable def PairCandidates (θ : Fin 1 → CubeVertex 2) :
    Finset ((CubeVertex 1 → CubeVertex 2) × (CubeVertex 1 → CubeVertex 2)) := by
  classical
  exact ((FeasibleMaps θ).product (FeasibleMaps θ)).filter
    (fun p => DMap p.1 ∩ DMap p.2 = DTheta θ)

def InducedMatches (Hedge : CubeVertex 2 → CubeVertex 2 → Prop)
    (Fedge : CubeVertex 1 → CubeVertex 1 → Prop)
    (f : CubeVertex 1 → CubeVertex 2) : Prop :=
  ∀ u v : CubeVertex 1, Hedge (f u) (f v) ↔ Fedge u v

noncomputable def PairSuccess (Hedge : CubeVertex 2 → CubeVertex 2 → Prop)
    (Fedge1 Fedge2 : CubeVertex 1 → CubeVertex 1 → Prop)
    (θ : Fin 1 → CubeVertex 2) :
    Finset ((CubeVertex 1 → CubeVertex 2) × (CubeVertex 1 → CubeVertex 2)) := by
  classical
  exact (PairCandidates θ).filter
    (fun p => InducedMatches Hedge Fedge1 p.1 ∧ InducedMatches Hedge Fedge2 p.2)

noncomputable def PairProb (Hedge : CubeVertex 2 → CubeVertex 2 → Prop)
    (Fedge1 Fedge2 : CubeVertex 1 → CubeVertex 1 → Prop)
    (θ : Fin 1 → CubeVertex 2) : ℝ :=
  ((PairSuccess Hedge Fedge1 Fedge2 θ).card : ℝ) /
    ((PairCandidates θ).card : ℝ)

noncomputable def AvgPairProb (Hedge : CubeVertex 2 → CubeVertex 2 → Prop)
    (Fedge1 Fedge2 : CubeVertex 1 → CubeVertex 1 → Prop) : ℝ :=
  (∑ θ ∈ ThetaH, PairProb Hedge Fedge1 Fedge2 θ) / (ThetaH.card : ℝ)

noncomputable def cH (Hedge : CubeVertex 2 → CubeVertex 2 → Prop)
    (m11 m12 m22 : ℝ) : ℝ :=
  m11 * AvgPairProb Hedge F0Edge F0Edge
    + m12 * AvgPairProb Hedge F0Edge F1Edge
    + m12 * AvgPairProb Hedge F1Edge F0Edge
    + m22 * AvgPairProb Hedge F1Edge F1Edge

noncomputable def OrientedEdgeCount
    (Hedge : CubeVertex 2 → CubeVertex 2 → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun p : CubeVertex 2 × CubeVertex 2 => p.1 ≠ p.2 ∧ Hedge p.1 p.2)).card

def CubeAdj2 (u v : CubeVertex 2) : Prop := CubeAdj u v

noncomputable def EdgeCount (Hedge : CubeVertex 2 → CubeVertex 2 → Prop) : ℝ :=
  (OrientedEdgeCount Hedge : ℝ) / 2

noncomputable def Q2EdgeCount : ℝ :=
  (OrientedEdgeCount CubeAdj2 : ℝ) / 2

noncomputable def Density (Hedge : CubeVertex 2 → CubeVertex 2 → Prop) : ℝ :=
  EdgeCount Hedge / Q2EdgeCount

noncomputable def Value (Hedge : CubeVertex 2 → CubeVertex 2 → Prop)
    (m11 m12 m22 : ℝ) : ℝ :=
  Density Hedge + cH Hedge m11 m12 m22

def MaxFive (a b c d e : ℝ) : ℝ :=
  max (max (max (max a b) c) d) e

noncomputable def MaxValue (m11 m12 m22 : ℝ) : ℝ :=
  MaxFive
    (Value H0Edge m11 m12 m22)
    (Value H1Edge m11 m12 m22)
    (Value H2Edge m11 m12 m22)
    (Value H3Edge m11 m12 m22)
    (Value H4Edge m11 m12 m22)

def PSD2 (m11 m12 m22 : ℝ) : Prop :=
  0 ≤ m11 ∧ 0 ≤ m22 ∧ 0 ≤ m11 * m22 - m12 * m12

def claim_1 : Prop :=
  (∀ m11 m12 m22 : ℝ,
    Value H0Edge m11 m12 m22 = 0 + m11 ∧
    Value H1Edge m11 m12 m22 = 1 / 4 + m11 / 2 + m12 / 2 ∧
    Value H2Edge m11 m12 m22 = 1 / 2 + m12 ∧
    Value H3Edge m11 m12 m22 = 1 / 2 + m11 / 4 + m12 / 2 + m22 / 4 ∧
    Value H4Edge m11 m12 m22 = 3 / 4 + m12 / 2 + m22 / 2) ∧
  PSD2 (2 / 3) (-1 / 3) (1 / 6) ∧
  MaxValue (2 / 3) (-1 / 3) (1 / 6) = 2 / 3

end Audit.A3500s13
