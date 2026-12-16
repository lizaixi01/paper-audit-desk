import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s9

open SimpleGraph

def monoCopy {V W : Type*} (G : SimpleGraph V) (F : SimpleGraph W) (c : G.edgeSet → Bool) : Prop :=
  ∃ f : F.Copy G, ∃ col : Bool, ∀ e : F.edgeSet, c (f.mapEdgeSet e) = col

def ramseyArrow {V W : Type*} (G : SimpleGraph V) (F : SimpleGraph W) : Prop :=
  ∀ c : G.edgeSet → Bool, monoCopy G F c

def claim_1 : Prop :=
  ∀ n : ℕ, ramseyArrow (completeGraph (Fin (2 * n))) (pathGraph n)

end Audit.A4784s9
