import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s4

noncomputable def matSpec {K : Type*} [Field K] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) : Set K :=
  {x | ∃ v : Fin k → K, v ≠ 0 ∧ A.mulVec v = x • v}

def euclideanDual {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * c i = 0}
  zero_mem' := by
    intro c hc
    simp
  add_mem' := by
    intro a b ha hb c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha c hc, hb c hc, add_zero]
  smul_mem' := by
    intro a b hb c hc
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (a * b i) * c i = a * (b i * c i) := by
      intro i hi
      rw [mul_assoc]
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, hb c hc, mul_zero]

def isLCD {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  C ⊓ euclideanDual C = ⊥

noncomputable def minDist {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : ℕ := by
  classical
  exact sInf {w | ∃ c ∈ C, c ≠ 0 ∧ w = (Finset.univ.filter (fun i => c i ≠ 0)).card}

def genIP {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) K) : Matrix (Fin k) (Fin n) K :=
  fun i j =>
    if h : (j : ℕ) < k then
      (if (i : ℕ) = (j : ℕ) then 1 else 0)
    else
      P i ⟨(j : ℕ) - k, by
        have hj : (j : ℕ) < n := j.isLt
        omega⟩

def claim_1 : Prop :=
  ∀ (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = p ^ m) (n k d : ℕ) (hkn : k ≤ n)
    (C : Submodule F (Fin n → F)) (P : Matrix (Fin k) (Fin (n - k)) F)
    (hgen : Submodule.span F (Set.range (genIP hkn P)) = C)
    (hdim : Module.finrank F C = k)
    (hdist : minDist C = d)
    (α : F) (hα : α ≠ 0),
    let Cα : Submodule F (Fin n → F) :=
      Submodule.span F (Set.range (genIP hkn (α • P)))
    isLCD Cα ↔ (-1 / α ^ 2) ∉ matSpec (P * P.transpose)

end Audit.A3454s4
