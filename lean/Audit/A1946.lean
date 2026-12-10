import Mathlib.Data.Set.Basic

set_option autoImplicit false

namespace Audit.A1946

def independentPair {V : Type} (v : Set V) (w : Set (Set V)) : Prop :=
  ∀ f ∈ w, v ⊆ f

def inStarCluster {V : Type} (facets : Set (Set V)) (v : Set V)
    (w : Set (Set V)) : Prop :=
  ∃ f ∈ facets, independentPair v {g | g = f ∨ g ∈ w}

def claim_1 : Prop :=
  ∀ (V : Type) (faces facets : Set (Set V)),
    (∀ v, v ∈ faces ↔ ∃ f ∈ facets, v ⊆ f) →
    (∀ v : Set V, inStarCluster facets v ∅ ↔ v ∈ faces) ∧
    (∀ (v : Set V) (w : Set (Set V)), w ⊆ facets →
      (independentPair v w ↔ w = ∅ ∨ inStarCluster facets v w))

end Audit.A1946
