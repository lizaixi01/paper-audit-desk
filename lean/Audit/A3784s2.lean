import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s2

universe u

variable {ι : Type u} {L : Type u} [Field L] [Fintype ι]

def dotProduct' (a b : ι → L) : L := ∑ i, a i * b i

def tgrsRow (α v : ι → L) (k t h : ℕ) (η : L) (j : ℕ) : ι → L :=
  fun i => v i * (if j = h then (α i) ^ h + η * (α i) ^ (k - 1 + t) else (α i) ^ j)

def tgrsCode (α v : ι → L) (k t h : ℕ) (η : L) : Submodule L (ι → L) :=
  Submodule.span L (Set.range fun j : Fin k => tgrsRow α v k t h η (j : ℕ))

def selfDual (C : Submodule L (ι → L)) : Prop :=
  ∀ b : ι → L, b ∈ C ↔ ∀ a ∈ C, dotProduct' a b = 0

def claim_1 : Prop :=
  ∀ (p t s m : ℕ), Nat.Prime p → p ≠ 2 → 0 < t → 0 < s → 0 < m → s ∣ m / 2 →
    ∀ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L)
      (_ : Fintype K) (_ : Fintype L) (_ : DecidableEq K),
      Fintype.card K = p ^ s → Fintype.card L = p ^ m →
      ∀ β : L, β ≠ 0 → (∀ a : K, algebraMap K L a ≠ β) →
      ∀ v : {x : K // x ≠ 0} → L,
        (∀ i : {x : K // x ≠ 0}, v i ^ 2 = (β + algebraMap K L (i : K))⁻¹) →
        selfDual
          (tgrsCode (fun i : {x : K // x ≠ 0} => β + algebraMap K L (i : K)) v
            ((p ^ s - 1) / 2) 1 ((p ^ s - 1) / 2 - 1) (-(2 : L) * β⁻¹))

end Audit.A3784s2
