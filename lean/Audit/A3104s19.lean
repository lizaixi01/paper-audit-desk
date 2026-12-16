import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s19

open Classical in
noncomputable def hammingDist {n : ℕ} {F : Type*} (u v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

noncomputable def minDist {n : ℕ} {F : Type*} [Field F] (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ hammingDist u v = d}

def IsLinearCode {n : ℕ} (F : Type*) [Field F] [Fintype F]
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ minDist C = d

def IsMDSCode {n : ℕ} (F : Type*) [Field F] [Fintype F]
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  IsLinearCode F C k d ∧ d = n - k + 1

noncomputable def hermitianDual {n : ℕ} (q : ℕ) (E : Type*) [Field E]
    (C : Submodule E (Fin n → E)) : Submodule E (Fin n → E) :=
  Submodule.span E {v : Fin n → E | ∀ w ∈ C, ∑ i : Fin n, v i * (w i) ^ q = 0}

noncomputable def hermitianHull {n : ℕ} (q : ℕ) (E : Type*) [Field E]
    (C : Submodule E (Fin n → E)) : Submodule E (Fin n → E) :=
  C ⊓ hermitianDual q E C

def EAQECC (q n k d c : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E),
    Fintype.card E = q ^ 2 ∧
    ∃ (H : Matrix (Fin (n - k)) (Fin n) E),
      Function.Injective H.mulVec ∧
      minDist (LinearMap.ker H.toLin') = d ∧
      (H * (H.map (fun a => a ^ q)).transpose).rank = c

def MDS_EAQECC (q n k d c : ℕ) : Prop :=
  EAQECC q n k d c ∧ n + c - k = 2 * (d - 1) ∧ c ≤ n - 1

def claim_1 : Prop :=
  ∀ (q n k : ℕ), IsPrimePow q → 2 < q →
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ q + 1 ∧ Nat.gcd n q = 1 ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1)) →
    q - 1 ≤ k → k < 2 * (q - 1) →
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E),
      Fintype.card E = q ^ 2 ∧
      ∃ (C D : Submodule E (Fin n → E)),
        IsMDSCode E C k (n - k + 1) ∧
        IsMDSCode E D (n - k) (k + 1) ∧
        Module.finrank E (hermitianHull q E C) = k - 2 ∧
        MDS_EAQECC q n 2 (n - k + 1) (n - 2 * k + 2) ∧
        MDS_EAQECC q n (n - 2 * k + 2) (k + 1) 2

end Audit.A3104s19
