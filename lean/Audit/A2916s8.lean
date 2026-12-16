import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s8

abbrev Vertex (k : Nat) : Type := Sum (Fin (k - 1) × Fin k) Unit

def groupEdge (k : Nat) (j : Fin (k - 1)) : Finset (Vertex k) :=
  Finset.univ.image (fun s : Fin k => Sum.inl (j, s))

def centralEdge (k : Nat) : Finset (Vertex k) :=
  (Finset.univ.filter (fun p : Fin (k - 1) × Fin k => p.2.val = 0)).image
    (fun p : Fin (k - 1) × Fin k => Sum.inl p) ∪ {Sum.inr Unit.unit}

def sunflowerEdges (k : Nat) : Finset (Finset (Vertex k)) :=
  (Finset.univ.image (groupEdge k)) ∪ {centralEdge k}

def vertexDegree (k : Nat) (i : Vertex k) : Nat :=
  ((sunflowerEdges k).filter (fun e : Finset (Vertex k) => i ∈ e)).card

noncomputable def adjEntry (k : Nat) (i : Vertex k) (g : Fin (k - 1) -> Vertex k) : Real :=
  if (insert i (Finset.univ.image g)) ∈ sunflowerEdges k then
    1 / (Nat.factorial (k - 1) : Real)
  else
    0

noncomputable def diagEntry (k : Nat) (i : Vertex k) (g : Fin (k - 1) -> Vertex k) : Real :=
  if ∀ t : Fin (k - 1), g t = i then (vertexDegree k i : Real) else 0

noncomputable def lapEntry (k : Nat) (i : Vertex k) (g : Fin (k - 1) -> Vertex k) : Real :=
  diagEntry k i g - adjEntry k i g

noncomputable def identEntry (k : Nat) (i : Vertex k) (g : Fin (k - 1) -> Vertex k) : Real :=
  if ∀ t : Fin (k - 1), g t = i then 1 else 0

noncomputable def tensorApply (k : Nat) (entry : Vertex k -> (Fin (k - 1) -> Vertex k) -> Real)
    (x : Vertex k -> Real) (i : Vertex k) : Real :=
  ∑ g : Fin (k - 1) -> Vertex k, entry i g * ∏ t : Fin (k - 1), x (g t)

def isHEigenvalue (k : Nat) (lam : Real) : Prop :=
  ∃ x : Vertex k -> Real, (∃ i : Vertex k, x i ≠ 0) ∧
    ∀ i : Vertex k,
      tensorApply k (fun a g => lam * identEntry k a g - lapEntry k a g) x i = 0

def isLargestHEigenvalue (k : Nat) (lam : Real) : Prop :=
  isHEigenvalue k lam ∧ ∀ mu : Real, isHEigenvalue k mu -> mu ≤ lam

def claim_1 : Prop :=
  ∀ k : Nat, Odd k -> 3 ≤ k ->
    isLargestHEigenvalue k 2

end Audit.A2916s8
