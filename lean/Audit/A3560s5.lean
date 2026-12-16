import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s5

def lapMult {V : Type} [Fintype V] [DecidableEq V] (mult : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (mult v w : ℤ) * (f v - f w)

def degDiv {V : Type} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v, D v

def deltaDiv {V : Type} [DecidableEq V] (q : V) : V → ℤ :=
  fun v => if v = q then 1 else 0

def redMat {V : Type} [Fintype V] [DecidableEq V] (mult : V → V → ℕ) (q : V) :
    Matrix {v : V // v ≠ q} {v : V // v ≠ q} ℚ :=
  fun i j => if i = j then (∑ w, (mult i.1 w : ℚ)) else -(mult i.1 j.1 : ℚ)

noncomputable def genInv {V : Type} [Fintype V] [DecidableEq V] (mult : V → V → ℕ) (q : V) : V → V → ℚ :=
  fun a b => if ha : a = q then 0 else if hb : b = q then 0 else
    ((redMat mult q)⁻¹) ⟨a, ha⟩ ⟨b, hb⟩

noncomputable def energyPair {V : Type} [Fintype V] [DecidableEq V] (mult : V → V → ℕ) (q : V)
    (D₁ D₂ : V → ℤ) : ℚ :=
  ∑ a, ∑ b, (D₁ a : ℚ) * genInv mult q a b * (D₂ b : ℚ)

def subDeg {V : Type} [Fintype V] [DecidableEq V] (q : V) (D : V → ℤ) : V → ℤ :=
  fun v => D v - degDiv D * deltaDiv q v

noncomputable def qPair {V : Type} [Fintype V] [DecidableEq V] (mult : V → V → ℕ) (q : V)
    (D E : V → ℤ) : ℚ :=
  energyPair mult q (subDeg q D) (subDeg q E)

noncomputable def bFun {V : Type} [Fintype V] [DecidableEq V] (mult : V → V → ℕ) (q : V) (D : V → ℤ) : ℚ :=
  qPair mult q (fun _ => 1) D

def charFun {V : Type} [DecidableEq V] (A : Finset V) : V → ℤ :=
  fun v => if v ∈ A then 1 else 0

def claim_1 : Prop :=
  ∀ (V : Type) (_inst1 : Fintype V) (_inst2 : DecidableEq V)
    (mult : V → V → ℕ),
    (∀ a b, mult a b = mult b a) →
    (∀ a, mult a a = 0) →
    (∀ a b, Relation.ReflTransGen (fun x y => mult x y ≠ 0) a b) →
    ∀ (q : V) (D E : V → ℤ) (f : V → ℤ) (A : Finset V),
      q ∉ A →
      (E = D + lapMult mult f →
        bFun mult q E = bFun mult q D + ∑ v, ((f v - f q : ℤ) : ℚ)) ∧
      (E = D - lapMult mult (charFun A) →
        bFun mult q E = bFun mult q D - (A.card : ℚ))

end Audit.A3560s5
