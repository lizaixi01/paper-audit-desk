import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s11

def frobPow (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] (m : ℕ) (x : E) : E :=
  x ^ ((Fintype.card F) ^ m)

def isPermQPoly (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] (f : E → E) : Prop :=
  (∃ c : Fin 5 → E, ∀ x : E, f x = ∑ i : Fin 5, c i * frobPow F (i : ℕ) x) ∧ Function.Bijective f

def Hcode (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] (k s h : ℕ) (eta : E) : Set (E → E) :=
  {f | ∃ a : ℕ → E, ∀ x : E,
    f x = (∑ i ∈ Finset.range k, a i * frobPow F (i * s) x) + eta * frobPow F h (a 0) * frobPow F (k * s) x}

def codeEquiv (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] (C₁ C₂ : Set (E → E)) : Prop :=
  ∃ (L₁ L₂ : E → E) (rho : E ≃+* E),
    isPermQPoly F L₁ ∧ isPermQPoly F L₂ ∧
    C₂ = {g | ∃ f ∈ C₁, ∃ c : Fin 5 → E,
      (∀ x : E, f x = ∑ i : Fin 5, c i * frobPow F (i : ℕ) x) ∧
      (∀ x : E, g x = L₁ (∑ i : Fin 5, rho (c i) * frobPow F (i : ℕ) (L₂ x)))}

def normHyp (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] (s : ℕ) (eta : E) : E :=
  ∏ i ∈ Finset.range 5, frobPow F (i * s) eta

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E] [Fintype E],
    Fintype.card E = (Fintype.card F) ^ 5 →
    ∀ (k s t g h : ℕ),
      k > 0 → s > 0 → t > 0 → g > 0 → h > 0 →
      Nat.gcd 5 s = 1 → Nat.gcd 5 t = 1 → (k = 2 ∨ k = 3) →
      ∀ (eta theta : E), eta ≠ 0 → theta ≠ 0 →
        normHyp F s eta ≠ (-1 : E) ^ (5 * k) →
        normHyp F t theta ≠ (-1 : E) ^ (5 * k) →
        ¬ ((s : ZMod 5) = (t : ZMod 5) ∨ (s : ZMod 5) = -(t : ZMod 5)) →
        ¬ codeEquiv F (Hcode F k s g eta) (Hcode F k t h theta)

end Audit.A3075s11
