import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s4

def evalPoly {F : Type} [Field F] (q n : ℕ) (c : Fin n → F) (x : F) : F :=
  ∑ i, c i * x ^ (q ^ i.val)

def Hcode {F : Type} [Field F] (q n k s h : ℕ) (η : F) : Set (Fin n → F) :=
  {c | ∃ a : ℕ → F, ∀ i : Fin n,
    c i =
      (∑ j ∈ Finset.range k, if i.val = (s * j) % n then a j else 0) +
      (if i.val = (s * k) % n then η * (a 0) ^ (q ^ h) else 0)}

def dualCode {F : Type} [Field F] (q n : ℕ) (C : Set (Fin n → F)) : Set (Fin n → F) :=
  {c | ∀ d ∈ C,
    (∑ t ∈ Finset.range n, (∑ i, c i * d i) ^ (q ^ t)) = 0}

def equivalentCodes {F : Type} [Field F] (q n : ℕ)
    (C C' : Set (Fin n → F)) : Prop :=
  ∃ L₁ L₂ : Fin n → F, ∃ ρ : F ≃+* F,
    Function.Bijective (evalPoly q n L₁) ∧
    Function.Bijective (evalPoly q n L₂) ∧
    (fun c => evalPoly q n c) '' C' =
      {g | ∃ d ∈ C, g = fun x =>
        evalPoly q n L₁
          (∑ i, ρ (d i) * (evalPoly q n L₂ x) ^ (q ^ i.val))}

def claim_1 : Prop :=
  ∀ (q n k s h : ℕ) (F : Type) [Field F] [Fintype F] (η : F),
    IsPrimePow q →
    0 < n →
    0 < k →
    k < n →
    0 < s →
    0 < h →
    Nat.Coprime n s →
    Fintype.card F = q ^ n →
    η ^ (∑ i ∈ Finset.range n, (q ^ s) ^ i) ≠ (-1 : F) ^ (n * k) →
    equivalentCodes q n
      (dualCode q n (Hcode q n k s h η))
      (Hcode q n (n - k) s (n - h) (-η))

end Audit.A3075s4
