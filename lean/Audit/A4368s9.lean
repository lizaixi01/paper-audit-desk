import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368s9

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
    ∀ (P C : Finset V) (lbL lbR : ℕ),
      (∀ u ∈ shore g P false, (neighG g u).card + s = lbR →
        (∀ B, P ⊆ B → Bip g s B → lbR ≤ (shore g B true).card → neighG g u ⊆ B) ∧
        (neighG g u ⊆ P → ∀ x ∈ shore g C false, s < (anti g (shore g P true) x).card →
          ∀ B, P ⊆ B → Bip g s B → x ∉ B)) ∧
      (∀ v ∈ shore g P true, (neighG g v).card + s = lbL →
        (∀ B, P ⊆ B → Bip g s B → lbL ≤ (shore g B false).card → neighG g v ⊆ B) ∧
        (neighG g v ⊆ P → ∀ x ∈ shore g C true, s < (anti g (shore g P true) x).card →
          ∀ B, P ⊆ B → Bip g s B → x ∉ B))

end Audit.A4368s9
