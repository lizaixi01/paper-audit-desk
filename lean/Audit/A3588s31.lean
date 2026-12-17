import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3588s31

abbrev WreathElement (R : Type) [Zero R] := ℤ × (ℤ →₀ R)

noncomputable def wreathMul {R : Type} [Ring R] (x y : WreathElement R) :
    WreathElement R :=
  (x.1 + y.1, x.2 + Finsupp.domCongr (Equiv.addRight x.1) y.2)

def basicMove {R : Type} [Ring R] (x : WreathElement R) : Prop :=
  x = (1, 0) ∨ x = (-1, 0) ∨ x = (0, Finsupp.single 0 1) ∨
    x = (0, Finsupp.single 0 (-1))

def atMostWordDistance {R : Type} [Ring R] (r : ℕ)
    (x y : WreathElement R) : Prop :=
  ∃ word : List (WreathElement R), word.length ≤ r ∧
    word.Forall basicMove ∧ word.foldl wreathMul x = y

def finiteAsymptoticDimension (R : Type) [Ring R] : Prop :=
  ∃ d : ℕ, ∀ r : ℕ, 0 < r → ∃ D : ℕ,
    ∃ families : Fin (d+1) → Set (Set (WreathElement R)),
      (∀ x, ∃ i, ∃ U ∈ families i, x ∈ U) ∧
      (∀ i, ∀ U ∈ families i, ∀ x ∈ U, ∀ y ∈ U, atMostWordDistance D x y) ∧
      ∀ i, ∀ U ∈ families i, ∀ V ∈ families i, U ≠ V →
        ∀ x ∈ U, ∀ y ∈ V, ¬atMostWordDistance (r-1) x y

abbrev Laurent (R : Type) [Semiring R] := AddMonoidAlgebra R ℤ

abbrev LaurentMatrix (R : Type) [Semiring R] := Matrix (Fin 2) (Fin 2) (Laurent R)

noncomputable def monomial {R : Type} [Ring R] (i : ℤ) : Laurent R :=
  AddMonoidAlgebra.single i 1

noncomputable def doubleExponents {R : Type} [Ring R] (p : ℤ →₀ R) : Laurent R :=
  p.sum (fun i a => AddMonoidAlgebra.single (2*i) a)

noncomputable def printedMatrix {R : Type} [Ring R] (n : ℤ) (p : ℤ →₀ R) :
    LaurentMatrix R :=
  !![monomial n, doubleExponents p; 0, monomial (-n)]

def printedRealisation (R : Type) [CommRing R] : Prop :=
  ∃ Φ : WreathElement R → LaurentMatrix R,
    Function.Injective Φ ∧ (∀ g, (Φ g).det = 1) ∧
    (∀ g h, Φ (wreathMul g h) = Φ g * Φ h) ∧
    (∀ M, (∃ g, Φ g = M) ↔ ∃ n p, M = printedMatrix n p)

def claim_1 : Prop :=
  printedRealisation ℤ ∧ ¬finiteAsymptoticDimension ℤ ∧
    ∀ p : ℕ, p.Prime → printedRealisation (ZMod p) ∧ finiteAsymptoticDimension (ZMod p)

end Audit.A3588s31
