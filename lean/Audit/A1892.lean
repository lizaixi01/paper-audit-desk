import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1892

def graphDegree (n : Nat) (edge : Nat → Nat → Bool) (i : Nat) : Nat :=
  ((List.range n).filter (edge i)).length

def degreeProduct (n : Nat) (edge : Nat → Nat → Bool) : Nat :=
  ((List.range n).map (graphDegree n edge)).prod

def edgeProduct (n : Nat) (edge : Nat → Nat → Bool) : Nat :=
  ((List.range n).map fun j =>
    (((List.range j).filter (edge j)).map (fun i =>
      graphDegree n edge i * graphDegree n edge j)).prod).prod

def starEdge (k a b : Nat) : Bool :=
  a != b && decide (a < k ∨ b < k)

def pathEdge (k a b : Nat) : Bool :=
  a != b && decide (max a b - min a b ≤ k)

def claim_1 : Prop :=
  ∀ k n i : Nat, 0 < k → k ≤ n → i < k → graphDegree n (starEdge k) i = n-k

def claim_2 : Prop :=
  ∀ k n : Nat, 0 < k → k+1 ≤ n → degreeProduct n (starEdge k) = (n-k)^k * k^(n-k)

def claim_3 : Prop :=
  ∀ k n : Nat, 0 < k → k+1 ≤ n →
    edgeProduct n (starEdge k) = (n-k)^(k*(n-k))*k^(k*(n-k))

def shortFactors (k n : Nat) : List Nat :=
  (List.range (n-1-k)).map (·+k)

def claim_4 : Prop :=
  ∀ k n : Nat, 0 < k → k+1 ≤ n → n ≤ 2*k →
    degreeProduct n (pathEdge k) = (n-1)*((shortFactors k n).map (·^2)).prod

def claim_5 : Prop :=
  ∀ k n : Nat, 0 < k → k+1 ≤ n → n ≤ 2*k →
    edgeProduct n (pathEdge k) = (n-1)^(n-1)*((shortFactors k n).map (fun i => i^(2*i))).prod

end Audit.A1892
