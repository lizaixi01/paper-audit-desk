import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s5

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

noncomputable def degreeG (g : Bigraph V) (v : V) :=
  (univ.filter (g.adj v)).card

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (g : Bigraph V) (s : ℕ), 0 < s →
    ∀ (C : Finset V) (u : V) (lbL lbR : ℕ),
      (u ∈ shore g C false → degreeG g u + s < lbR →
        ∀ B, Bip g s B → lbR ≤ (shore g B true).card → u ∉ B) ∧
      (u ∈ shore g C true → degreeG g u + s < lbL →
        ∀ B, Bip g s B → lbL ≤ (shore g B false).card → u ∉ B)

end Audit.A4368s5
