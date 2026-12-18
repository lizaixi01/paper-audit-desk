import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s1

open scoped BigOperators

def polynomialPart {F : Type} [Field F] (k : ℕ) (x : F) : (Fin k → F) →ₗ[F] F :=
  ∑ i : Fin k, (LinearMap.mulRight F (x ^ (i : ℕ))).comp (LinearMap.proj i)

def twistedPart {F : Type} [Field F] (k t h : ℕ) (η x : F) : (Fin k → F) →ₗ[F] F :=
  if hh : h < k then
    (LinearMap.mulRight F (x ^ (k-1+t))).comp ((LinearMap.mulLeft F η).comp (LinearMap.proj ⟨h,hh⟩))
  else 0

def evaluationMap {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α v : Fin n → F) (η : F) :
    (Fin k → F) →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun j => (LinearMap.mulLeft F (v j)).comp (polynomialPart k (α j) + twistedPart k t h η (α j))

def code {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α v : Fin n → F) (η : F) :
    Submodule F (Fin n → F) :=
  LinearMap.range (evaluationMap k t h α v η)

def selfDual {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ z : Fin n → F, z ∈ C ↔ ∀ w ∈ C, ∑ i : Fin n, z i * w i = 0

noncomputable def distance {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {w : ℕ | ∃ c : Fin n → F, c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = w}

noncomputable def defect {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℤ :=
  (n : ℤ) + 1 - (Module.finrank F C : ℤ) - (distance C : ℤ)

noncomputable def evaluationWeights {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (m : ℕ) :
    Fin n → F := fun i => ∑ j ∈ Finset.univ.erase i, ((α i - α j)⁻¹) ^ (2 ^ (m - 1))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (t k s m : ℕ), 0 < t → 0 < k → 0 < s → 0 < m → s ∣ m → t ≤ 2^(s-1)-2 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2^m →
    ∀ (K : Subfield F), Nat.card K = 2^s →
    ∀ (α : Fin (2^s) → F), Function.Injective α → Set.range α = (K : Set F) →
    ∀ (η : F), η ≠ 0 →
    let C := code (2^(s-1)) t (2^(s-1)-t) α (evaluationWeights α m) η
    selfDual C ∧ defect C = (m : ℤ) ∧ m ≤ t

end Audit.A3784s1
