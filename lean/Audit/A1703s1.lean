import Mathlib

set_option autoImplicit false

namespace Audit.A1703s1

def IsInducedMatching {V : Type} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ a b : V, s(a, b) ∈ M → a ≠ b ∧ G.Adj a b) ∧
  (∀ a b c d : V, s(a, b) ∈ M → s(c, d) ∈ M → s(a, b) ≠ s(c, d) →
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d)

def IsMaximumInducedMatching {V : Type} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsInducedMatching G M ∧
  ∀ N : Finset (Sym2 V), IsInducedMatching G N → N.card ≤ M.card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u1 u2 : V),
    G.Adj v u1 → G.Adj v u2 → G.Adj u1 u2 → G.degree v = 2 →
    (∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧
      ((s(v, u1) ∈ M ∨ s(v, u2) ∈ M) ∨
       (∀ a b : V, a = v ∨ a = u1 ∨ a = u2 → s(a, b) ∉ M))) ∧
    ((3 ≤ G.degree u1 ∨ 3 ≤ G.degree u2) →
      ∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧ (s(v, u1) ∈ M ∨ s(v, u2) ∈ M))

end Audit.A1703s1
