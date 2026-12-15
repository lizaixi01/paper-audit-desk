import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s4

/-- The Laplacian operator acting on integer-valued functions. -/
def lap (V : Type) [Fintype V] (e : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (e v w : ℤ) * (f v - f w)

/-- Degree of a divisor. -/
def degDiv {V : Type} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v, D v

/-- The Laplacian matrix. -/
def lapMatrix {V : Type} [Fintype V] [DecidableEq V] (e : V → V → ℕ) : Matrix V V ℚ :=
  Matrix.of fun v w =>
    if v = w then (∑ u, (e v u : ℚ)) else -(e v w : ℚ)

/-- The energy pairing with respect to a generalized inverse `L` of the Laplacian matrix. -/
def pair {V : Type} [Fintype V] [DecidableEq V] (L : Matrix V V ℚ) (D1 D2 : V → ℤ) : ℚ :=
  ∑ v, ∑ w, (D1 v : ℚ) * L v w * (D2 w)

/-- The q-energy of a divisor. -/
def qEnergy {V : Type} [Fintype V] [DecidableEq V] (L : Matrix V V ℚ) (q : V) (D : V → ℤ) : ℚ :=
  pair L (fun v => D v - if v = q then degDiv D else 0)
        (fun v => D v - if v = q then degDiv D else 0)

/-- Characteristic function of a finite set of vertices. -/
def chi {V : Type} [DecidableEq V] (A : Finset V) : V → ℤ :=
  fun v => if v ∈ A then 1 else 0

/-- Size of the (A, complement of A)-cut. -/
def cutSize {V : Type} [Fintype V] [DecidableEq V] (e : V → V → ℕ) (A : Finset V) : ℤ :=
  ∑ v ∈ A, ∑ w, if w ∈ A then 0 else (e v w : ℤ)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (e : V → V → ℕ),
    (∀ v, e v v = 0) →
    (∀ v w, e v w = e w v) →
    ∀ L : Matrix V V ℚ, lapMatrix e * L * lapMatrix e = lapMatrix e →
    ∀ (q : V) (D : V → ℤ),
      -- part (a)
      (∀ (E : V → ℤ) (f : V → ℤ), E = D + lap V e f →
        qEnergy L q E =
          qEnergy L q D + ∑ v, ((D v + E v : ℤ) : ℚ) * f v - 2 * (degDiv E : ℚ) * f q) ∧
      -- part (b)
      (∀ (E : V → ℤ) (A : Finset V), q ∉ A → E = D - lap V e (chi A) →
        qEnergy L q E = qEnergy L q D - ∑ v ∈ A, ((D v + E v : ℤ) : ℚ) ∧
        ((∀ v ∈ A, 0 ≤ E v) →
          qEnergy L q E ≤ qEnergy L q D - (cutSize e A : ℚ)))

end Audit.A3560s4
