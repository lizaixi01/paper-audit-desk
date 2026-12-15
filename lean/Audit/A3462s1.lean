import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3462s1

noncomputable def uEGRL (Fq : Type) [Field Fq] (n : ℕ) (α : Fin n → Fq) (i : Fin n) : Fq :=
  ∏ j ∈ Finset.univ.erase i, (α i - α j)⁻¹

noncomputable def rEGRL (Fq : Type) [Field Fq] (n : ℕ) (α : Fin n → Fq)
    (M : Matrix (Fin 2) (Fin 2) Fq) : Matrix (Fin 2) (Fin 2) Fq :=
  Matrix.transpose (Matrix.of ![![0, -1], ![-1, -∑ i, α i]]) *
    (Matrix.transpose M)⁻¹

noncomputable def gEGRL (Fq : Type) [Field Fq] (n k : ℕ) (α : Fin n → Fq)
    (v : Fin n → Fq) (b : Fq) (M : Matrix (Fin 2) (Fin 2) Fq) :
    Matrix (Fin k) (Fin (n + 3)) Fq :=
  Matrix.of (fun i j =>
    if h : j.val < n then
      v ⟨j.val, h⟩ * α ⟨j.val, h⟩ ^ i.val
    else if j.val = n then
      if i.val + 2 = k then M 0 0 else if i.val + 1 = k then M 1 0 else 0
    else if j.val = n + 1 then
      if i.val + 2 = k then M 0 1 else if i.val + 1 = k then M 1 1 else 0
    else
      if i.val = 0 then b else 0)

noncomputable def hEGRL (Fq : Type) [Field Fq] (n k : ℕ) (α : Fin n → Fq)
    (v : Fin n → Fq) (b : Fq) (M : Matrix (Fin 2) (Fin 2) Fq) :
    Matrix (Fin (n - k + 3)) (Fin (n + 3)) Fq :=
  Matrix.of (fun i j =>
    if h : j.val < n then
      if i.val = 0 then 1
      else uEGRL Fq n α ⟨j.val, h⟩ / v ⟨j.val, h⟩ * α ⟨j.val, h⟩ ^ (i.val - 1)
    else if j.val = n then
      if i.val + 2 = n - k + 3 then rEGRL Fq n α M 0 0
      else if i.val + 1 = n - k + 3 then rEGRL Fq n α M 1 0
      else 0
    else if j.val = n + 1 then
      if i.val + 2 = n - k + 3 then rEGRL Fq n α M 0 1
      else if i.val + 1 = n - k + 3 then rEGRL Fq n α M 1 1
      else 0
    else
      if i.val = 0 then -b⁻¹ * ∑ s, v s else 0)

def claim_1 : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq],
    IsPrimePow (Fintype.card Fq) →
    ∀ (n k : ℕ) (α : Fin n → Fq) (v : Fin n → Fq) (b : Fq)
      (M : Matrix (Fin 2) (Fin 2) Fq),
      n ≤ Fintype.card Fq →
      4 ≤ k → k ≤ n - 1 →
      Function.Injective α →
      b ≠ 0 →
      (∀ i, v i ≠ 0) →
      IsUnit M →
      Matrix.rank (hEGRL Fq n k α v b M) = n + 3 - k ∧
      gEGRL Fq n k α v b M * Matrix.transpose (hEGRL Fq n k α v b M) = 0

end Audit.A3462s1
