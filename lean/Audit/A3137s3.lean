import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s3

noncomputable def alphaRow (m : ℕ) (E : Type*) [Field E] (α : E) :
    Matrix (Fin 1) (Fin m) E := fun _ i => α ^ (i : ℕ)

noncomputable def firstCol (m : ℕ) (Fq : Type*) [Field Fq] :
    Matrix (Fin m) (Fin 1) Fq := fun i _ => if (i : ℕ) = 0 then 1 else 0

noncomputable def sMat (m r : ℕ) (Fq : Type*) [Field Fq]
    (S' : Matrix (Fin m) (Fin (r - 1)) Fq) : Matrix (Fin m) (Fin r) Fq :=
  fun i j => if h : (j : ℕ) = 0 then (if (i : ℕ) = 0 then 1 else 0)
    else S' i ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩

noncomputable def cMat (r n : ℕ) (Fq : Type*) [Field Fq]
    (C' : Matrix (Fin r) (Fin (n - r)) Fq) : Matrix (Fin r) (Fin n) Fq :=
  fun i j => if h : (j : ℕ) < r then (if i = ⟨(j : ℕ), h⟩ then 1 else 0)
    else C' i ⟨(j : ℕ) - r, by have := j.isLt; omega⟩

noncomputable def hMat (n k : ℕ) (E : Type*) [Field E]
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) E) :
    Matrix (Fin (n - k - 1)) (Fin n) E :=
  fun i j => if h : (j : ℕ) < k + 1 then -R ⟨(j : ℕ), h⟩ i
    else if (j : ℕ) = k + 1 + (i : ℕ) then 1 else 0

noncomputable def rankWeight (Fq : Type*) [Field Fq] (E : Type*) [Field E] [Algebra Fq E]
    (n : ℕ) (v : Fin n → E) : ℕ :=
  Module.finrank Fq (Submodule.span Fq (Set.range v))

noncomputable def systemFC (q m n k r : ℕ) (Fq E : Type*) [Field Fq] [Field E]
    [Algebra Fq E] (α : E) (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) E) :
    Set (Matrix (Fin m) (Fin (r - 1)) Fq × Matrix (Fin r) (Fin (n - r)) Fq) :=
  {p | alphaRow m E α * (sMat m r Fq p.1).map (algebraMap Fq E) *
        (cMat r n Fq p.2).map (algebraMap Fq E) *
        (hMat n k E R).transpose = 0}

noncomputable def systemFM (q m n k r : ℕ) (Fq E : Type*) [Field Fq] [Field E]
    [Algebra Fq E] (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) E) :
    Set (Matrix (Fin r) (Fin (n - r)) Fq) :=
  {C' | ((cMat r n Fq C').map (algebraMap Fq E) *
      (hMat n k E R).transpose).rank < r}

noncomputable def claim_1 : Prop :=
  ∀ (q m n k r : ℕ) (Fq E : Type*) [Field Fq] [Fintype Fq] [Field E] [Fintype E]
    [Algebra Fq E] [DecidableEq Fq] [DecidableEq E],
    Fintype.card Fq = q →
    Fintype.card E = q ^ m →
    ∀ (α : E), LinearIndependent Fq (fun i : Fin m => α ^ (i : ℕ)) →
    ∀ (Cc : Submodule E (Fin n → E)), Module.finrank E Cc = k →
    ∀ (y e : Fin n → E),
      y - e ∈ Cc →
      rankWeight Fq E n e = r →
      (∀ e' : Fin n → E, y - e' ∈ Cc → rankWeight Fq E n e' ≤ r → e' = e) →
      ∀ (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) E),
        (∀ c : Fin n → E,
          c ∈ Cc ⊔ Submodule.span E {y} ↔ (hMat n k E R).mulVec c = 0) →
        systemFM q m n k r Fq E R
          = {C' : Matrix (Fin r) (Fin (n - r)) Fq |
              ∃ S' : Matrix (Fin m) (Fin (r - 1)) Fq,
                (S', C') ∈ systemFC q m n k r Fq E α R}

end Audit.A3137s3
