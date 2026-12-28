import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s41

def signToInt : Bool → ℤ
  | true => 1
  | false => -1

structure SignedGraph (V : Type) where
  base : SimpleGraph V
  sign : base.edgeSet → Bool

def SignedGraph.negate {V : Type} (sg : SignedGraph V) : SignedGraph V :=
  { base := sg.base
    sign := fun e => !(sg.sign e) }

noncomputable def SignedGraph.adjMatrix {V : Type} (sg : SignedGraph V) : Matrix V V ℤ :=
  fun u v =>
    @dite ℤ (s(u, v) ∈ sg.base.edgeSet)
      (Classical.propDecidable (s(u, v) ∈ sg.base.edgeSet))
      (fun h => signToInt (sg.sign ⟨s(u, v), h⟩))
      (fun _ => 0)

def claim_1 : Prop :=
  ∀ (V : Type) (_ : Fintype V) (sg : SignedGraph V),
    SignedGraph.adjMatrix (SignedGraph.negate sg) =
      -(SignedGraph.adjMatrix sg)

end Audit.A3636s41
