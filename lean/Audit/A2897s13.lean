import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s13

def mateSwap {V : Type*} [DecidableEq V] (x y z : V) (M : V → V) : V → V :=
  fun v => if v = x then x else if v = y then z else if v = z then y else M v

def colourSwap {V : Type*} [DecidableEq V] (x y z : V) (c : V → V → ℕ) : V → V → ℕ :=
  fun u v =>
    if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then 0
    else if (u = y ∧ v = z) ∨ (u = z ∧ v = y) then 1
    else c u v

def auxDigraph {V : Type*} (G : ℕ → SimpleGraph V)
    (M : V → V) (c : V → V → ℕ) : V → V → Prop :=
  fun u v =>
    ∃ t, M u = t ∧ u ≠ t ∧ v ≠ t ∧ (G (c u t)).Adj u v

def inNeighbours {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (x : V) : Finset V :=
  Finset.univ.filter (D · x)

def claim_1 : Prop := by
  classical
  exact
    ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
      n ≥ 4 →
      Fintype.card V = n →
      ∀ (G : ℕ → SimpleGraph V) (M : V → V) (c : V → V → ℕ)
        (x y z z' : V),
        x ≠ y → x ≠ z → x ≠ z' → y ≠ z → y ≠ z' → z ≠ z' →
        Function.Involutive M →
        M x = y →
        M z = z → M z' = z' →
        c x y = 2 →
        (∀ u v, u ≠ v → M u = v → M v = u) →
        (n / 2 - 1) ≤ (inNeighbours (auxDigraph G M c) x).card →
        let M' := mateSwap x y z M
        let c' := colourSwap x y z c
        let D' := auxDigraph G M' c'
        (n / 2 - 1) - 1 ≤
          (inNeighbours D' x \ {x, z, z'}).card

end Audit.A2897s13
