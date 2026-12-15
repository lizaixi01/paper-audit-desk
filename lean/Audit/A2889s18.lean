import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s18

noncomputable def hammingWeight (F : Type*) [Field F] (n : ℕ) (v : Fin n → F) : ℕ :=
  Set.ncard {i : Fin n | v i ≠ 0}

noncomputable def minDist (F : Type*) [Field F] (n : ℕ) (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {d : ℕ | ∃ v : Fin n → F, v ∈ C ∧ v ≠ 0 ∧ hammingWeight F n v = d}

def IsLinearCode (F : Type*) [Field F] (n k d : ℕ) (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧ minDist F n C = d

def IsMDSCode (F : Type*) [Field F] (n k d : ℕ) (C : Submodule F (Fin n → F)) : Prop :=
  IsLinearCode F n k d C ∧ d = n - k + 1

def hermitianDualSet (q n : ℕ) (F : Type*) [Field F] (C : Submodule F (Fin n → F)) :
    Set (Fin n → F) :=
  {v : Fin n → F | ∀ w ∈ C, ∑ i : Fin n, v i * (w i) ^ q = 0}

noncomputable def hermitianDual (q n : ℕ) (F : Type*) [Field F]
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  Submodule.span F (hermitianDualSet q n F C)

noncomputable def hermitianHull (q n : ℕ) (F : Type*) [Field F]
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  C ⊓ hermitianDual q n F C

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ q = p ^ r

def EAQECC (q : ℕ) (n k d c : ℤ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F),
    Fintype.card F = q ^ 2 ∧
    ∃ C : Submodule F (Fin n.toNat → F),
      ∃ kk : ℕ, IsLinearCode F n.toNat kk d.toNat C ∧
        k = (kk : ℤ) - (Module.finrank F (hermitianHull q n.toNat F C) : ℤ) ∧
        c = n - (kk : ℤ) - (Module.finrank F (hermitianHull q n.toNat F C) : ℤ)

def IsMDSEAQECC (q : ℕ) (n k d c : ℤ) : Prop :=
  EAQECC q n k d c ∧ n + c - k = 2 * (d - 1)

def claim_1 : Prop :=
  ∀ q n k : ℕ, 2 < q → IsPrimePower q →
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ q + 1 ∧ Nat.gcd n q = 1 ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
    1 ≤ k → k < q - 1 →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = q ^ 2 ∧
      ∃ C D : Submodule F (Fin n → F),
        IsMDSCode F n k (n - k + 1) C ∧
        IsMDSCode F n (n - k) (k + 1) D ∧
        Module.finrank F (hermitianHull q n F C) = k - 1 ∧
        IsMDSEAQECC q (n : ℤ) 1 ((n : ℤ) - (k : ℤ) + 1) ((n : ℤ) - 2 * (k : ℤ) + 1) ∧
        IsMDSEAQECC q (n : ℤ) ((n : ℤ) - 2 * (k : ℤ) + 1) ((k : ℤ) + 1) 1

end Audit.A2889s18
