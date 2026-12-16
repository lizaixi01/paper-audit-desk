import Mathlib
import Audit.A3462
import Audit.A3462s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4502

open Audit.A3462s1

lemma uEGRL_eq_uu (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (α : Fin n → F) (i : Fin n) :
    uEGRL F n α i = Audit.A3462.uu F n α i := by
  classical
  simp only [uEGRL, Audit.A3462.uu]
  calc
    (∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹) =
        ∏ j ∈ Finset.univ.erase i,
          (if j = i then 1 else (α i - α j)⁻¹) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hji]
    _ = ∏ j, (if j = i then 1 else (α i - α j)⁻¹) :=
      Finset.prod_erase _ (by simp)

lemma rEGRL_eq (F : Type) [Field F] (n : ℕ) (α : Fin n → F)
    (M : Matrix (Fin 2) (Fin 2) F) :
    rEGRL F n α M =
      (Matrix.of ![![0, -1], ![-1, -∑ i, α i]]) * M.transpose⁻¹ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [rEGRL, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

lemma egrl_A_eq (F : Type) [Field F] (n : ℕ) (α : Fin n → F) :
    (show Matrix (Fin 2) (Fin 2) F from
      fun a c => if a = 0 ∧ c = 0 then 0 else if a = 0 ∧ c = 1 then -1
        else if a = 1 ∧ c = 0 then -1 else -∑ i, α i) =
      Matrix.of ![![0, -1], ![-1, -∑ i, α i]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.of_apply]

lemma rEGRL_apply_eq (F : Type) [Field F] (n : ℕ) (α : Fin n → F)
    (M : Matrix (Fin 2) (Fin 2) F) (a b : Fin 2) :
    rEGRL F n α M a b =
      (Matrix.of ![![0, -1], ![-1, -∑ i, α i]] * M.transpose⁻¹) a b := by
  rw [rEGRL_eq]

lemma gEGRL_eq_genMat (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (hk2 : 2 ≤ k) (α : Fin n → F) (v : Fin n → F) (b : F)
    (M : Matrix (Fin 2) (Fin 2) F) :
    gEGRL F n k α v b M = Audit.A3462.genMat F n k α v b M := by
  ext i j
  have hi_lt := i.isLt
  have e2 : i.val = k - 2 ↔ i.val + 2 = k := by
    constructor <;> intro h <;> omega
  have e1 : i.val = k - 1 ↔ i.val + 1 = k := by
    constructor <;> intro h <;> omega
  by_cases hj : j.val < n
  · simp [gEGRL, Audit.A3462.genMat, Matrix.of_apply, hj]
  · by_cases hjn : j.val = n
    · simp [gEGRL, Audit.A3462.genMat, Matrix.of_apply, hj, hjn, e2, e1]
    · by_cases hjn1 : j.val = n + 1
      · simp [gEGRL, Audit.A3462.genMat, Matrix.of_apply, hj, hjn, hjn1, e2, e1]
      · simp [gEGRL, Audit.A3462.genMat, Matrix.of_apply, hj, hjn, hjn1]

lemma hEGRL_eq_parMat (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n - 1)
    (α : Fin n → F) (v : Fin n → F) (b : F)
    (M : Matrix (Fin 2) (Fin 2) F) :
    hEGRL F n k α v b M = Audit.A3462.parMat F n k α v b M := by
  classical
  ext i j
  have e0 : i.val - 1 = n - k ↔ i.val + 2 = n - k + 3 := by omega
  have e1 : i.val - 1 = n - k + 1 ↔ i.val + 1 = n - k + 3 := by omega
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    by_cases hj : j.val < n
    · simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj]
    · by_cases hjn : j.val = n
      · have hz : 0 + 2 ≠ n - k + 3 := by omega
        simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj, hjn, hz]
      · by_cases hjn1 : j.val = n + 1
        · have hz : 0 + 2 ≠ n - k + 3 := by omega
          simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj, hjn, hjn1, hz]
        · have hjn2 : j.val = n + 2 := by omega
          simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj, hjn, hjn1, hjn2]
  · have hi' : i ≠ 0 := by
      intro h
      apply hi
      exact congrArg Fin.val h
    by_cases hj : j.val < n
    · simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj, uEGRL_eq_uu]
    · by_cases hjn : j.val = n
      · simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj, hjn, e0, e1, rEGRL_apply_eq, egrl_A_eq]
      · by_cases hjn1 : j.val = n + 1
        · simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj, hjn, hjn1, e0, e1, rEGRL_apply_eq, egrl_A_eq]
        · simp [hEGRL, Audit.A3462.parMat, Matrix.of_apply, hi', hj, hjn, hjn1]

theorem solution : Audit.A3462.claim_1 ↔ Audit.A3462s1.claim_1 := by
  classical
  constructor
  · intro h Fq _ _ hcard n k α v b M hn hk hkn ha hb hv hM
    have hMdet : M.det ≠ 0 := by
      have hu : IsUnit M.det := Matrix.isUnit_iff_isUnit_det M |>.mp hM
      exact hu.ne_zero
    have hh := h Fq n k hk hkn α ha v hv b hb M hMdet
    constructor
    · simpa only [hEGRL_eq_parMat Fq n k hk hkn] using hh.2
    · simpa only [gEGRL_eq_genMat Fq n k (by omega), hEGRL_eq_parMat Fq n k hk hkn] using hh.1
  · intro h F _ _ _ n k hk hkn α ha v hv b hb M hM
    have hcard : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
    have hn : n ≤ Fintype.card F := by
      simpa using Fintype.card_le_of_injective α ha
    have hMunit : IsUnit M := Matrix.isUnit_iff_isUnit_det M |>.mpr (isUnit_iff_ne_zero.mpr hM)
    have hh := h F hcard n k α v b M hn hk hkn ha hb hv hMunit
    constructor
    · simpa only [hEGRL_eq_parMat F n k hk hkn, gEGRL_eq_genMat F n k (by omega)] using hh.2
    · simpa only [hEGRL_eq_parMat F n k hk hkn] using hh.1

end Sub.S4502
