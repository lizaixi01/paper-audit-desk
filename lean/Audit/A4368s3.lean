import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s3

open Finset
open scoped Classical

structure Bigraph (V : Type) where
  side : V → Bool
  adj : V → V → Prop
  symm : ∀ x y, adj x y → adj y x
  cross : ∀ x y, adj x y → side x ≠ side y

variable {V : Type} [Fintype V]

noncomputable def shore (g : Bigraph V) (B : Finset V) (k : Bool) :=
  B.filter fun v => g.side v = k

noncomputable def anti (g : Bigraph V) (B : Finset V) (u : V) :=
  B.filter fun v => g.side u ≠ g.side v ∧ ¬ g.adj u v

def Bip (g : Bigraph V) (s : ℕ) (B : Finset V) :=
  ∀ u ∈ B, (anti g B u).card ≤ s

noncomputable def rhsBound (g : Bigraph V) (s : ℕ) (P C fixed summands : Finset V) : ℤ :=
  (P.card : ℤ) + (C.filter (fun v => ∀ u ∈ fixed, g.adj u v)).card +
    ∑ u ∈ summands, min ((s : ℤ) - (anti g P u).card) ((anti g C u).card : ℤ)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (g : Bigraph V) (s : ℕ), 0 < s →
    ∀ P C B : Finset V, Disjoint P C → P ⊆ B → B ⊆ P ∪ C → Bip g s B →
      (shore g B true = shore g P true →
        ((shore g B false).card : ℤ) ≤ rhsBound g s (shore g P false) (shore g C false)
          (shore g P true) (shore g P true)) ∧
      (shore g B false = shore g P false →
        ((shore g B true).card : ℤ) ≤ rhsBound g s (shore g P true) (shore g C true)
          (shore g P false) (shore g univ false))

end Audit.A4368s3
