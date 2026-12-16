import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s8

open SimpleGraph

def monoCopy {V W : Type*} (G : SimpleGraph V) (F : SimpleGraph W) (c : G.edgeSet → Bool) : Prop :=
  ∃ f : F.Copy G, ∃ col : Bool, ∀ e : F.edgeSet, c (f.mapEdgeSet e) = col

def ramseyArrow {V W : Type*} (G : SimpleGraph V) (F : SimpleGraph W) : Prop :=
  ∀ c : G.edgeSet → Bool, monoCopy G F c

noncomputable def sizeRamseyPath (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (k : ℕ) (G : SimpleGraph (Fin k)),
    Nat.card G.edgeSet = m ∧ ramseyArrow G (pathGraph n)}

def claim_1 : Prop :=
  ∀ n : ℕ,
    (sizeRamseyPath n : ℝ) ≥ (1 + Real.sqrt 2) * n - 2 ∧
    (sizeRamseyPath n : ℝ) ≥ (9 / 4 : ℝ) * n

end Audit.A4784s8
