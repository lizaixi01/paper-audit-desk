import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3462s1

noncomputable def uVec {K : Type*} [Field K] {n : ℕ} (α : Fin n → K) (i : Fin n) : K :=
  ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹

noncomputable def rMat {K : Type*} [Field K] {n : ℕ} (α : Fin n → K)
    (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.transpose (![![0, -1], ![-1, -∑ i : Fin n, α i]] : Matrix (Fin 2) (Fin 2) K)
    * (Matrix.transpose M)⁻¹

noncomputable def hEGRL {K : Type*} [Field K] (n k : ℕ) (α v : Fin n → K) (b : K)
    (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin (n - k + 3)) (Fin (n + 3)) K :=
  fun r c =>
    if hr : (r : ℕ) = 0 then
      if (c : ℕ) < n then 1
      else if (c : ℕ) = n + 2 then -b⁻¹ * ∑ i : Fin n, v i else 0
    else if hc : (c : ℕ) < n then
      let i : Fin n := ⟨(c : ℕ), hc⟩
      uVec α i / v i * (α i) ^ ((r : ℕ) - 1)
    else if (c : ℕ) = n then
      if (r : ℕ) - 1 = n - k then rMat α M 0 0
      else if (r : ℕ) - 1 = n - k + 1 then rMat α M 1 0 else 0
    else if (c : ℕ) = n + 1 then
      if (r : ℕ) - 1 = n - k then rMat α M 0 1
      else if (r : ℕ) - 1 = n - k + 1 then rMat α M 1 1 else 0
    else 0

noncomputable def gEGRL {K : Type*} [Field K] (n k : ℕ) (α v : Fin n → K) (b : K)
    (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin k) (Fin (n + 3)) K :=
  fun r c =>
    if hc : (c : ℕ) < n then
      let i : Fin n := ⟨(c : ℕ), hc⟩
      v i * (α i) ^ (r : ℕ)
    else if (c : ℕ) = n then
      if (r : ℕ) = k - 2 then M 0 0 else if (r : ℕ) = k - 1 then M 1 0 else 0
    else if (c : ℕ) = n + 1 then
      if (r : ℕ) = k - 2 then M 0 1 else if (r : ℕ) = k - 1 then M 1 1 else 0
    else
      if (r : ℕ) = 0 then b else 0

def claim_1 : Prop :=
  ∀ {K : Type*} [Field K] (n k : ℕ) (α v : Fin n → K) (b : K)
    (M : Matrix (Fin 2) (Fin 2) K),
    Function.Injective α → b ≠ 0 → (∀ i, v i ≠ 0) → IsUnit M.det →
    4 ≤ k → k ≤ n - 1 →
    (hEGRL n k α v b M).rank = n + 3 - k ∧
      gEGRL n k α v b M * Matrix.transpose (hEGRL n k α v b M) = 0

end Audit.A3462s1
