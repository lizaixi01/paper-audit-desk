import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s8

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

noncomputable def neighG (g : Bigraph V) (v : V) :=
  univ.filter (g.adj v)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (g : Bigraph V) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ) (u v : V) (B : Finset V), Bip g s B →
      ((g.side u = false → g.side v = false →
        (neighG g u ∩ neighG g v).card + 2*s < lbR → lbR ≤ (shore g B true).card →
          ¬ (u ∈ B ∧ v ∈ B)) ∧
       (g.side u = true → g.side v = true →
        (neighG g u ∩ neighG g v).card + 2*s < lbL → lbL ≤ (shore g B false).card →
          ¬ (u ∈ B ∧ v ∈ B)))

end Audit.A4368s8
