import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s9

abbrev AN (F : Type) [Field F] (pt : Polynomial F) : Type :=
  Polynomial F ⧸ Ideal.span {pt}

abbrev DualAN (F : Type) [Field F] (pt : Polynomial F) : Type :=
  AddChar (AN F pt) ℂ

def IsBohrSpace (F : Type) [Field F] (pt : Polynomial F) (B : Set (AN F pt)) : Prop :=
  ∃ Γ : Set (DualAN F pt), B = {x | ∀ γ ∈ Γ, γ x = 1}

def FreqSet (F : Type) [Field F] (pt : Polynomial F) (B : Set (AN F pt)) : Set (DualAN F pt) :=
  {γ | ∀ x ∈ B, γ x = 1}

noncomputable def rk (F : Type) [Field F] [Fintype F] (pt : Polynomial F) (B : Set (AN F pt)) : ℕ :=
  Nat.log (Nat.card F) (Nat.card {γ : DualAN F pt // γ ∈ FreqSet F pt B})

def claim_1 : Prop :=
  ∀ (q n : ℕ) (F : Type) [Field F] [Fintype F],
    Nat.card F = q →
    Odd q →
    (∃ pr e : ℕ, pr.Prime ∧ 0 < e ∧ q = pr ^ e) →
    1 ≤ n →
    ∀ pt : Polynomial F,
      Irreducible pt →
      pt.natDegree = n →
      ∀ B : Set (AN F pt), IsBohrSpace F pt B →
      ∀ c : AN F pt, c ≠ 0 →
        IsBohrSpace F pt ((fun x => c * x) '' B) ∧
        rk F pt ((fun x => c * x) '' B) = rk F pt B

end Audit.A3491s9
