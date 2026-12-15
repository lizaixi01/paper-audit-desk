import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s54

noncomputable def commonNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card

noncomputable def condII {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) : Prop :=
  ((G.maxDegree : ℤ) ^ 2 - (G.maxDegree : ℤ) * ((k : ℤ) - (l : ℤ) + 1) >
      (l : ℤ) * ((Fintype.card V : ℤ) - 1)) ∧
  (∀ u v : V, u ≠ v →
    (G.Adj u v → commonNbrs G u v = k) ∧ (¬ G.Adj u v → commonNbrs G u v = l))

noncomputable def irregularGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v : V, G.degree u ≠ G.degree v

noncomputable def stronglyRegularGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) : Prop :=
  (∃ d : ℕ, ∀ v : V, G.degree v = d) ∧
  (∃ u v : V, G.Adj u v) ∧
  (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) ∧
  (∀ u v : V, u ≠ v → G.Adj u v → commonNbrs G u v = k) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → commonNbrs G u v = l)

def starK (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => u.val = 0 ∨ v.val = 0)

def friendshipG (t : ℕ) : SimpleGraph (Fin (2 * t + 1)) :=
  SimpleGraph.fromRel (fun u v =>
    u.val = 0 ∨ v.val = 0 ∨
      (u.val % 2 = 1 ∧ v.val = u.val + 1) ∨
      (v.val % 2 = 1 ∧ u.val = v.val + 1))

def claim_1 : Prop :=
  (∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (k l : ℕ),
      k ≤ l → stronglyRegularGraph G k l → condII G k l) ∧
  (∀ n : ℕ, 3 ≤ n → ∀ (_ : DecidableRel (starK n).Adj),
    irregularGraph (starK n) ∧ condII (starK n) 0 1) ∧
  (∀ t : ℕ, 2 ≤ t → ∀ (_ : DecidableRel (friendshipG t).Adj),
    irregularGraph (friendshipG t) ∧ condII (friendshipG t) 1 1)

end Audit.A3835s54
