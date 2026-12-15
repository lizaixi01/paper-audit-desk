import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s4

def multDeg {V : Type} [Fintype V] (e : V → V → ℕ) (v : V) : ℕ :=
  ∑ w, e v w

def lapMatrix {V : Type} [Fintype V] [DecidableEq V] (e : V → V → ℕ) : Matrix V V ℚ :=
  fun i j => if i = j then (multDeg e i : ℚ) else -(e i j : ℚ)

def lapOp {V : Type} [Fintype V] (e : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (e v w : ℤ) * (f v - f w)

def divDeg {V : Type} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v, D v

def charFun {V : Type} [DecidableEq V] (A : Finset V) : V → ℤ :=
  fun v => if v ∈ A then 1 else 0

def shiftedDiv {V : Type} [Fintype V] [DecidableEq V] (q : V) (D : V → ℤ) : V → ℚ :=
  fun v => (D v : ℚ) - (if v = q then (divDeg D : ℚ) else 0)

def qEnergy {V : Type} [Fintype V] [DecidableEq V] (L : Matrix V V ℚ) (q : V) (D : V → ℤ) : ℚ :=
  ∑ i, ∑ j, shiftedDiv q D i * L i j * shiftedDiv q D j

def cutSize {V : Type} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (A : Finset V) : ℚ :=
  ∑ v ∈ A, ∑ w ∈ (Finset.univ \ A), (e v w : ℚ)

def isConnectedGraph {V : Type} (e : V → V → ℕ) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun a b => e a b ≠ 0) u v

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (q : V) (L : Matrix V V ℚ),
    (∀ v w, e v w = e w v) →
    (∀ v, e v v = 0) →
    isConnectedGraph e →
    lapMatrix e * L * lapMatrix e = lapMatrix e →
    ((∀ (D E : V → ℤ) (f : V → ℤ),
      (∀ v, E v = D v + lapOp e f v) →
      qEnergy L q E =
        qEnergy L q D + (∑ v, ((D v + E v : ℤ) : ℚ) * (f v : ℚ)) -
          2 * (divDeg E : ℚ) * (f q : ℚ)) ∧
    (∀ (D E : V → ℤ) (A : Finset V),
      q ∉ A →
      (∀ v, E v = D v - lapOp e (charFun A) v) →
      qEnergy L q E = qEnergy L q D - ∑ v ∈ A, ((D v + E v : ℤ) : ℚ) ∧
      ((∀ v ∈ A, 0 ≤ E v) → qEnergy L q E ≤ qEnergy L q D - cutSize e A)))

end Audit.A3560s4
