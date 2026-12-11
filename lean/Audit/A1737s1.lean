import Mathlib

set_option autoImplicit false

namespace Audit.A1737s1

def UEdge (V : Type) : Type := Quot (fun p q : V × V => p = q ∨ p = (q.2, q.1))

def mkEdge {V : Type} (a b : V) : UEdge V := Quot.mk _ (a, b)

def neighSet {V : Type} (E : Set (UEdge V)) (x : V) : Set V := {w | mkEdge x w ∈ E}

def commonNeighSet {V : Type} (E : Set (UEdge V)) (u v : V) : Set V := neighSet E u ∩ neighSet E v

def edgeInfluenceSet {V : Type} (Ei Ecal : Set (UEdge V)) (u v : V) : Set (UEdge V) := {e | ∃ w, e = mkEdge u w ∧ mkEdge v w ∈ Ei ∧ w ∈ commonNeighSet Ecal u v}

def claim_1 : Prop := ∀ (Vc : Type) (Ec : Set (UEdge Vc)) (Pc : UEdge Vc → ℝ), (∀ e ∈ Ec, 0 < Pc e ∧ Pc e ≤ 1) → ∀ (i : ℕ) (u v : Vc), mkEdge u v ∈ Ec → ∀ (Ei : Set (UEdge Vc)), Ei ⊆ Ec → edgeInfluenceSet Ei Ec u v = {e | ∃ w, e = mkEdge u w ∧ mkEdge v w ∈ Ei ∧ w ∈ commonNeighSet Ec u v}

end Audit.A1737s1
