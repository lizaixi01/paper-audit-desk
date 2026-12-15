import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s22

noncomputable def wt {K : Type*} [Zero K] {n : ℕ} (v : Fin n → K) : ℕ :=
  Nat.card {i : Fin n // v i ≠ 0}

noncomputable def irrCyclicCode (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n N : ℕ) (α : L) : Submodule K (Fin n → K) :=
  (LinearMap.pi (fun i : Fin n =>
    (Algebra.trace K L).comp (LinearMap.mulLeft K ((α ^ N) ^ (i : ℕ))))).range

noncomputable def minWt {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : ℕ :=
  sInf (wt '' {v : Fin n → K | v ∈ C ∧ v ≠ 0})

noncomputable def weightEnum {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (Nat.card {v : Fin n → K // v ∈ C ∧ wt v = i} : ℤ) *
      (Polynomial.X : Polynomial ℤ) ^ i

def IsCyclicCode {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ v ∈ C, (fun i : Fin n =>
    v ⟨((i : ℕ) + n - 1) % n,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩) ∈ C

def claim_1 : Prop :=
  ∀ (p s t ℓ d j : ℕ), p.Prime → 0 < s → t.Prime → Odd t → 0 < ℓ →
    d < ℓ → orderOf ((p ^ s : ℕ) : ZMod (t ^ ℓ)) = t ^ d →
    ∀ (K L : Type) (_ : Field K) (_ : Field L) (_ : Fintype K) (_ : Fintype L)
      (_ : Algebra K L),
      Fintype.card K = p ^ s → Fintype.card L = (p ^ s) ^ (t ^ d) →
      ∀ (α : L), IsPrimitiveRoot α ((p ^ s) ^ (t ^ d) - 1) →
      let q : ℕ := p ^ s
      let m : ℕ := t ^ d
      let r : ℕ := q ^ m
      let N : ℕ := (r - 1) / t ^ j
      let n : ℕ := (r - 1) / N
      1 ≤ j → j ≤ ℓ → 1 < N →
      (j ≤ ℓ - d →
        n = t ^ j ∧
        Module.finrank K (irrCyclicCode K L n N α) = 1 ∧
        minWt (irrCyclicCode K L n N α) = t ^ j ∧
        (∀ v ∈ irrCyclicCode K L n N α, v ≠ 0 → wt v = t ^ j) ∧
        weightEnum (irrCyclicCode K L n N α)
          = 1 + Polynomial.C ((q : ℤ) - 1) *
              (Polynomial.X : Polynomial ℤ) ^ (t ^ j)) ∧
      (ℓ - d < j →
        n = t ^ j ∧
        Module.finrank K (irrCyclicCode K L n N α) = t ^ (j - (ℓ - d)) ∧
        IsCyclicCode (irrCyclicCode K L n N α) ∧
        weightEnum (irrCyclicCode K L n N α)
          = ∑ w ∈ Finset.range (t ^ (r - ℓ + d) + 1),
              Polynomial.C ((t ^ (j - ℓ + d)).choose w : ℤ) *
                (Polynomial.X : Polynomial ℤ) ^ (t ^ (ℓ - d) * w))

end Audit.A3443s22
