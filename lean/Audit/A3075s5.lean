import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s5

open Finset in
def IsQPolyN (Fq : Type) [Field Fq] [Fintype Fq] (E : Type) [Field E] (n : ℕ)
    (f : E → E) : Prop :=
  ∃ a : ℕ → E, ∀ x : E,
    f x = ∑ i ∈ Finset.range n, a i * x ^ ((Fintype.card Fq) ^ i)

def Hcode (Fq : Type) [Field Fq] [Fintype Fq] (E : Type) [Field E]
    (k s h : ℕ) (η : E) : Set (E → E) :=
  {f | ∃ a : ℕ → E, ∀ x : E,
    f x = (∑ i ∈ Finset.range k, a i * x ^ ((Fintype.card Fq) ^ (s * i)))
      + η * (a 0) ^ ((Fintype.card Fq) ^ h) * x ^ ((Fintype.card Fq) ^ (s * k))}

def NormSS (Fq : Type) [Field Fq] [Fintype Fq] (E : Type) [Field E]
    (n s : ℕ) (η : E) : E :=
  η ^ (∑ i ∈ Finset.range n, (Fintype.card Fq) ^ (s * i))

def EquivCodes (Fq : Type) [Field Fq] [Fintype Fq] (E : Type) [Field E]
    [Algebra Fq E] (n : ℕ) (C1 C2 : Set (E → E)) : Prop :=
  ∃ (L1 L2 : E → E),
    IsQPolyN Fq E n L1 ∧ Function.Bijective L1 ∧
    IsQPolyN Fq E n L2 ∧ Function.Bijective L2 ∧
    ∃ (ρ : Fq ≃+* Fq) (σ : E ≃+* E),
      (∀ x : Fq, σ ((algebraMap Fq E) x) = (algebraMap Fq E) (ρ x)) ∧
      C2 = (fun f : E → E => fun x => L1 (σ (f (σ.symm (L2 x))))) '' C1

def claim_1 : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] (E : Type) [Field E] [Fintype E] [Algebra Fq E],
    ∀ (n k s t g h : ℕ),
      0 < s → 0 < t → 0 < g → 0 < h →
      Nat.Coprime n s → Nat.Coprime n t → 2 ≤ k → k + 2 ≤ n →
      Module.finrank Fq E = n →
      ∀ η θ : E,
        NormSS Fq E n s η ≠ (-1 : E) ^ (n * k) →
        NormSS Fq E n t θ ≠ (-1 : E) ^ (n * k) →
        EquivCodes Fq E n (Hcode Fq E k s g η) (Hcode Fq E k t h θ) ↔
          ((Int.ModEq (n : ℤ) (s : ℤ) (t : ℤ) ∧ Int.ModEq (n : ℤ) (g : ℤ) (h : ℤ) ∧
              ∃ (c d : E), c ≠ 0 ∧ d ≠ 0 ∧
                ∃ (ρ : Fq ≃+* Fq) (j r : ℕ),
                  (∀ x : Fq, ρ x = x ^ ((ringChar Fq) ^ j)) ∧
                  θ * c ^ (((Fintype.card Fq) ^ h : ℤ) - 1)
                    * d ^ (((Fintype.card Fq) ^ (r + h) : ℤ)
                        - ((Fintype.card Fq) ^ (r + s * k) : ℤ))
                    = η ^ ((ringChar Fq) ^ j * (Fintype.card Fq) ^ r))
          ∨ (Int.ModEq (n : ℤ) (s : ℤ) (-(t : ℤ)) ∧ Int.ModEq (n : ℤ) (g : ℤ) (-(h : ℤ)) ∧
              ∃ (c d : E), c ≠ 0 ∧ d ≠ 0 ∧
                ∃ (ρ : Fq ≃+* Fq) (j r : ℕ),
                  (∀ x : Fq, ρ x = x ^ ((ringChar Fq) ^ j)) ∧
                  c ^ (((Fintype.card Fq) ^ g : ℤ) - 1)
                    * d ^ (((Fintype.card Fq) ^ (r + g) : ℤ)
                        - ((Fintype.card Fq) ^ (r + s * k) : ℤ))
                    = η ^ ((ringChar Fq) ^ j * (Fintype.card Fq) ^ r)
                        * θ ^ ((Fintype.card Fq) ^ (s * k))))

end Audit.A3075s5
