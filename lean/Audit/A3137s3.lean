import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3137s3

open scoped Matrix BigOperators

def expansion {F K : Type} [Field F] [Field K] [Algebra F K] {m n : ℕ}
    (B : Module.Basis (Fin m) F K) (v : Fin n → K) : Matrix (Fin m) (Fin n) F :=
  fun i j => B.repr (v j) i

noncomputable def weight {F K : Type} [Field F] [Field K] [Algebra F K] {m n : ℕ}
    (B : Module.Basis (Fin m) F K) (v : Fin n → K) : ℕ := (expansion B v).rank

def parity {K : Type} [Ring K] {n k : ℕ}
    (R : Matrix (Fin (k+1)) (Fin (n-k-1)) K) : Matrix (Fin (n-k-1)) (Fin n) K :=
  fun i j => if h : j.val < k+1 then -R ⟨j.val,h⟩ i
    else if j.val-(k+1)=i.val then 1 else 0

def coefficient {F : Type} [Field F] {r n : ℕ}
    (C : Matrix (Fin r) (Fin (n-r)) F) : Matrix (Fin r) (Fin n) F :=
  fun i j => if h : j.val < r then if i.val=j.val then 1 else 0
    else C i ⟨j.val-r,Nat.sub_lt_sub_right (Nat.le_of_not_gt h) j.isLt⟩

def support {F : Type} [Field F] {m r : ℕ}
    (S : Matrix (Fin m) (Fin (r-1)) F) : Matrix (Fin m) (Fin r) F :=
  fun i j => if h : j.val=0 then if i.val=0 then 1 else 0
    else S i ⟨j.val-1,Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr h) j.isLt⟩

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (m n k r : ℕ),
    1 ≤ r → r ≤ n → k+1 ≤ n →
    ∀ (α : K) (B : Module.Basis (Fin m) F K),
    (∀ i : Fin m, B i=α^(i : ℕ)) →
    ∀ (Code : Submodule K (Fin n → K)),
    Module.finrank K Code=k →
    ∀ (y c e : Fin n → K), c ∈ Code → y=c+e → weight B e=r →
    (∀ c' ∈ Code, ∀ e' : Fin n → K, y=c'+e' → weight B e' ≤ r → c'=c ∧ e'=e) →
    ∀ R : Matrix (Fin (k+1)) (Fin (n-k-1)) K,
      (∀ v : Fin n → K, v ᵥ* (parity R)ᵀ=0 ↔ v ∈ Code ⊔ Submodule.span K {y}) →
      ∀ C : Matrix (Fin r) (Fin (n-r)) F,
        ((coefficient C).map (algebraMap F K) * (parity R)ᵀ).rank < r ↔
        ∃ S : Matrix (Fin m) (Fin (r-1)) F,
          ((fun i : Fin m => α^(i : ℕ)) ᵥ* (support S).map (algebraMap F K)) ᵥ*
            ((coefficient C).map (algebraMap F K) * (parity R)ᵀ) = 0

end Audit.A3137s3
