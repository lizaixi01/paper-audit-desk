import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s3

def hammingWeight {n : ℕ} {F : Type} [Zero F] [DecidableEq F] (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

noncomputable def minDist {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℕ := by
  classical
  exact if h : ∃ k, ∃ v ∈ C, v ≠ 0 ∧ hammingWeight v = k then Nat.find h else 0

def griesmerSum (q k d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (d + q ^ i - 1) / q ^ i

def hasParameters {F : Type} [Field F] [Fintype F] [DecidableEq F] {n q k d : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧ minDist C = d ∧ n = griesmerSum q k d

def cyclicCodeOfGenerator {F : Type} [Field F] {n : ℕ} (g : Polynomial F) :
    Submodule F (Fin n → F) where
  carrier := {v | ∃ P : Polynomial F, (∀ i, v i = P.coeff i.val) ∧
    P.degree < (n : WithBot ℕ) ∧ g ∣ P}
  add_mem' := by
    intro a b ha hb
    obtain ⟨P, hP, hPdeg, hPdiv⟩ := ha
    obtain ⟨Q, hQ, hQdeg, hQdiv⟩ := hb
    refine ⟨P + Q, ?_, ?_, ?_⟩
    · intro i
      simp [hP i, hQ i]
    · exact lt_of_le_of_lt (Polynomial.degree_add_le P Q) (max_lt_iff.mpr ⟨hPdeg, hQdeg⟩)
    · exact dvd_add hPdiv hQdiv
  zero_mem' := by
    refine ⟨0, ?_, ?_, ?_⟩
    · intro i
      simp
    · simp
    · exact dvd_zero g
  smul_mem' := by
    intro a v hv
    obtain ⟨P, hP, hPdeg, hPdiv⟩ := hv
    obtain ⟨R, hR⟩ := hPdiv
    refine ⟨a • P, ?_, ?_, ?_⟩
    · intro i
      simp [hP i]
    · exact lt_of_le_of_lt (Polynomial.degree_smul_le a P) hPdeg
    · refine ⟨a • R, ?_⟩
      rw [hR]
      simp [mul_smul_comm]

noncomputable def bchGenerator (Fq Fqm : Type) [Field Fq] [DecidableEq Fq] [Field Fqm]
    [Algebra Fq Fqm] (α : Fqm) (δ : ℕ) : Polynomial Fq :=
  ((List.range (δ - 1)).map fun i => minpoly Fq (α ^ (i + 1))).foldl
    (fun a b => lcm a b) 1

noncomputable def bchCode (Fq Fqm : Type) [Field Fq] [DecidableEq Fq] [Field Fqm]
    [Algebra Fq Fqm] (n : ℕ) (α : Fqm) (δ : ℕ) : Submodule Fq (Fin n → Fq) :=
  cyclicCodeOfGenerator (bchGenerator Fq Fqm α δ)

noncomputable def tildeBCHCode (Fq Fqm : Type) [Field Fq] [DecidableEq Fq] [Field Fqm]
    [Algebra Fq Fqm] (n : ℕ) (α : Fqm) (δ : ℕ) : Submodule Fq (Fin n → Fq) :=
  cyclicCodeOfGenerator ((Polynomial.X - 1) * bchGenerator Fq Fqm α δ)

def claim_1 : Prop :=
  ∀ (p s m : ℕ), Nat.Prime p → 0 < s → 1 < m →
    ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq],
      Fintype.card Fq = p ^ s →
      ∀ (Fqm : Type) [Field Fqm] [Fintype Fqm] [Algebra Fq Fqm],
        Module.finrank Fq Fqm = m → Fintype.card Fqm = (p ^ s) ^ m →
        ∀ α : Fqm, α ≠ 0 → (∀ x : Fqm, x ≠ 0 → ∃ i : ℕ, α ^ i = x) →
          hasParameters (q := p ^ s) (k := m)
              (d := (((p ^ s) - 1) * (p ^ s) ^ (m - 1) - 1) + 1)
              (tildeBCHCode Fq Fqm ((p ^ s) ^ m - 1) α
                (((p ^ s) - 1) * (p ^ s) ^ (m - 1) - 1)) ∧
            hasParameters (q := p ^ s) (k := m + 1)
              (d := ((p ^ s) - 1) * (p ^ s) ^ (m - 1) - 1)
              (bchCode Fq Fqm ((p ^ s) ^ m - 1) α
                (((p ^ s) - 1) * (p ^ s) ^ (m - 1) - 1))

end Audit.A3424s3
