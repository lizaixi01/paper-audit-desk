import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s2

def minorDet {a b : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin a) (Fin b) R) (S : Finset (Fin a)) (T : Finset (Fin b)) : R :=
  if h : S.card = T.card then
    Matrix.det (M.submatrix (fun i => S.orderEmbOfFin rfl i)
      (fun i => T.orderEmbOfFin rfl (Fin.cast h i)))
  else
    0

def firstIdx {n k : ℕ} (hk : k + 1 ≤ n) (i : Fin (k + 1)) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

def secondIdx {n k : ℕ} (i : Fin (n - k - 1)) : Fin n :=
  ⟨i.val + (k + 1), by have h := i.isLt; omega⟩

def parityMatrix {n k : ℕ} {F : Type*} [Field F]
    (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) F) :
    Matrix (Fin (n - k - 1)) (Fin n) F :=
  fun i j => if h : j.val < k + 1 then - R ⟨j.val, h⟩ i
    else if j.val - (k + 1) = i.val then 1 else 0

def claim_1 : Prop :=
  ∀ (q m n k r : ℕ) (Fq Fqm : Type) [Field Fq] [Field Fqm] [Algebra Fq Fqm]
      [Fintype Fq] [Fintype Fqm],
    Fintype.card Fq = q → Module.finrank Fq Fqm = m →
    ∀ (α : Fqm),
      LinearIndependent Fq (fun i : Fin m => α ^ i.val) →
      Submodule.span Fq (Set.range (fun i : Fin m => α ^ i.val)) = ⊤ →
      ∀ (hk : k + 1 ≤ n)
        (R : Matrix (Fin (k + 1)) (Fin (n - k - 1)) Fqm)
        (Cc : Matrix (Fin r) (Fin n) Fq),
        ∃ σ : Finset (Fin (n - k - 1)) → Finset (Fin (n - k - 1)) → ℤ,
          ∀ J : Finset (Fin (n - k - 1)), J.card = r →
            minorDet ((Cc.map (algebraMap Fq Fqm)) * (parityMatrix R).transpose)
                Finset.univ J =
              ∑ T1 ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))),
                ∑ T2 ∈ J.powerset,
                  if T1.card + T2.card = r then
                    ((-1 : Fqm) ^ σ J T2) *
                      minorDet R T1 (J \ T2) *
                      algebraMap Fq Fqm
                        (minorDet Cc Finset.univ
                          ((T1.image (firstIdx hk)) ∪ (T2.image secondIdx)))
                  else 0

end Audit.A3137s2
