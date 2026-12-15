import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701s50

def EdgeRel (V : Type) (E : V → V → Prop) : Prop :=
  (∀ u, ¬ E u u) ∧ ∀ u v, E u v → E v u

def IsConnected (V : Type) (E : V → V → Prop) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun x y => E x y ∨ E y x) u v

def IsBipartite (V : Type) (E : V → V → Prop) : Prop :=
  ∃ color : V → Bool, ∀ u v, E u v → color u ≠ color v

def IsDistance (V : Type) (dist : V → V → Nat) : Prop :=
  (∀ u v, dist u v = 0 ↔ u = v) ∧
  (∀ u v, dist u v = dist v u) ∧
  (∀ u v w, dist u w ≤ dist u v + dist v w)

def DistanceLayer (V : Type) (dist : V → V → Nat) (w : V) (k : Nat) : Set V :=
  {v : V | dist w v = k}

def claim_1 : Prop :=
  ∀ (V : Type) (E : V → V → Prop) (w : V) (dist : V → V → Nat) (k : Nat),
    EdgeRel V E →
    IsConnected V E →
    IsBipartite V E →
    IsDistance V dist →
    1 ≤ k →
    DistanceLayer V dist w k =
      {v : V | ∀ u : V, (E v u ∨ E u v) →
        u ∈ DistanceLayer V dist w (k - 1)}

end Audit.A3701s50
