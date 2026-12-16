import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s7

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

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (g : Bigraph V) (s : ℕ), 0 < s →
    ∀ (P : Finset V) (lbL lbR ubL ubR : ℕ), ubL < lbL ∨ ubR < lbR →
      ¬∃ B, P ⊆ B ∧ Bip g s B ∧
        lbL ≤ (shore g B false).card ∧ (shore g B false).card ≤ ubL ∧
        lbR ≤ (shore g B true).card ∧ (shore g B true).card ≤ ubR

end Audit.A4368s7
