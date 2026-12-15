import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s1

noncomputable def hammingWeight {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def minDistance {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingWeight c) ∧
    (∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = d)

def isMDSCode {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∃ k d : ℕ, Module.finrank F C = k ∧ minDistance C d ∧ d + k = n + 1

def euclideanDual {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * c i = 0}
  add_mem' := by
    intro b₁ b₂ hb₁ hb₂ c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hb₁ c hc, hb₂ c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r b hb c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb c hc, mul_zero]

def hermitianDual {F E : Type} [Field F] [Field E] [Fintype F] {n : ℕ}
    (emb : F →+* E) (C : Submodule F (Fin n → F)) : Submodule E (Fin n → E) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * (emb (c i)) ^ (Fintype.card F) = 0}
  add_mem' := by
    intro b₁ b₂ hb₁ hb₂ c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hb₁ c hc, hb₂ c hc, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r b hb c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb c hc, mul_zero]

def claim_1 : Prop :=
  ∀ (p m q : ℕ), p.Prime → 0 < m → q = p ^ m →
  ∀ (F E : Type) [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra F E],
    Fintype.card F = q → Fintype.card E = q ^ 2 →
  ∀ (n k d : ℕ) (C : Submodule F (Fin n → F)),
    Module.finrank F C = k → minDistance C d →
    (isMDSCode C ↔ isMDSCode (euclideanDual C)) ∧
    (isMDSCode C ↔ isMDSCode (hermitianDual (algebraMap F E) C)) ∧
    (isMDSCode C ↔
      ∀ G : Matrix (Fin k) (Fin n) F,
        Submodule.span F (Set.range fun i => G i) = C →
        ∀ s : Finset (Fin n), s.card = k →
          LinearIndependent F (fun j : s => fun i : Fin k => G i (j : Fin n)))

end Audit.A3454s1
