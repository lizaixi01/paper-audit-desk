import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s51

open scoped BigOperators

noncomputable def hammingWeight {Fq : Type} [Zero Fq] {n : ℕ} (x : Fin n → Fq) : ℕ :=
  Set.ncard {i : Fin n | x i ≠ 0}

noncomputable def spanPoints {Fq : Type} [Field Fq] {n k : ℕ}
    (c : Fin n → (Fin k → Fq)) (R : Finset (Fin n)) : Submodule Fq (Fin k → Fq) :=
  Submodule.span Fq (c '' R)

noncomputable def locality {Fq : Type} [Field Fq] (n k : ℕ)
    (c : Fin n → (Fin k → Fq)) (i : Fin n) : ℕ :=
  sInf {m : ℕ | ∃ R : Finset (Fin n), R.card = m ∧ i ∉ R ∧
    c i ∈ spanPoints c R}

noncomputable def encode {Fq : Type} [Field Fq] {n k : ℕ}
    (c : Fin n → (Fin k → Fq)) (x : Fin k → Fq) : Fin n → Fq :=
  fun i => ∑ j, c i j * x j

def HasDistance {Fq : Type} [Field Fq] (n k d : ℕ)
    (c : Fin n → (Fin k → Fq)) : Prop :=
  (∀ x : Fin k → Fq, x ≠ 0 → d ≤ hammingWeight (encode c x)) ∧
  ∃ x : Fin k → Fq, x ≠ 0 ∧ hammingWeight (encode c x) = d

def HasInformationLocality {Fq : Type} [Field Fq] (n k r : ℕ)
    (c : Fin n → (Fin k → Fq)) : Prop :=
  ∃ I : Finset (Fin n), spanPoints c I = ⊤ ∧
    ∀ i ∈ I, locality n k c i ≤ r

def IsRDCode {Fq : Type} [Field Fq] (n k r d : ℕ)
    (c : Fin n → (Fin k → Fq)) : Prop :=
  HasInformationLocality n k r c ∧ HasDistance n k d c

def IsOptimal {Fq : Type} [Field Fq] (n k r d : ℕ)
    (c : Fin n → (Fin k → Fq)) : Prop :=
  IsRDCode n k r d c ∧
  n - k = (Nat.ceil ((k : ℚ) / r) : ℕ) + d - 2

def claim_1 : Prop :=
  ∀ (Fq : Type) [Field Fq] (n k r d : ℕ),
    0 < r → 0 < k → 0 < d → r < d + 3 → r ∣ k → r < k →
    n = k + k / r + d - 2 →
    ∀ c : Fin n → (Fin k → Fq),
      IsOptimal n k r d c →
      ∃ I Cp Cpp : Finset (Fin n),
        I ∪ Cp ∪ Cpp = Finset.univ ∧
        Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
        (∀ i ∈ I ∪ Cp, locality n k c i = r) ∧
        (∀ i ∈ Cpp, r < locality n k c i)

end Audit.A3755s51
