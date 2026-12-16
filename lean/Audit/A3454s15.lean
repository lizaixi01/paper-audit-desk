import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s15

noncomputable def paperConj (q : ℕ) (K : Type*) [Field K] (x : K) : K := x ^ q

noncomputable def paperConjMatrix (q : ℕ) (K : Type*) [Field K] (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  fun i j => paperConj q K (A i j)

noncomputable def paperBlockG (K : Type*) [Field K] (k n : ℕ) (hkn : k ≤ n)
    (P : Matrix (Fin k) (Fin (n - k)) K) : Matrix (Fin k) (Fin n) K :=
  fun i j =>
    if h : j.val < k then (if i.val = j.val then 1 else 0)
    else P i ⟨j.val - k, by have hj := j.isLt; omega⟩

noncomputable def paperRowCode (K : Type*) [Field K] (k n : ℕ)
    (G : Matrix (Fin k) (Fin n) K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range (fun i : Fin k => G i))

noncomputable def paperHermFunctional (q : ℕ) (K : Type*) [Field K] (n : ℕ)
    (c : Fin n → K) : (Fin n → K) →ₗ[K] K :=
  ∑ i : Fin n, (paperConj q K (c i)) • (LinearMap.proj i : (Fin n → K) →ₗ[K] K)

noncomputable def paperHermDual (q : ℕ) (K : Type*) [Field K] (n : ℕ)
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  ⨅ c : C, LinearMap.ker (paperHermFunctional q K n (c : Fin n → K))

noncomputable def paperWeight (K : Type*) [Field K] (n : ℕ) (c : Fin n → K) : ℕ :=
  Set.ncard {i : Fin n | c i ≠ 0}

noncomputable def paperMinDist (K : Type*) [Field K] (n : ℕ)
    (C : Submodule K (Fin n → K)) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, ∃ e ∈ C, c ≠ e ∧ paperWeight K n (c - e) = d}

noncomputable def claim_1 : Prop :=
  ∀ (p m q : ℕ), p.Prime → 0 < m → q = p ^ m →
  ∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = q ^ 2 →
  ∀ (n k d : ℕ) (hkn : k ≤ n) (P : Matrix (Fin k) (Fin (n - k)) K),
  let G := paperBlockG K k n hkn P
  let C := paperRowCode K k n G
  Module.finrank K C = k →
  paperMinDist K n C = d →
  ∀ (α : K), α ≠ 0 →
  let Gα := paperBlockG K k n hkn (α • P)
  let Cα := paperRowCode K k n Gα
  (Module.finrank K Cα = k ∧ paperMinDist K n Cα = d ∧
    Cα ⊓ paperHermDual q K n Cα = ⊥) ↔
  ¬ ∃ v : Fin k → K, v ≠ 0 ∧
    (P * (paperConjMatrix q K k (n - k) P).transpose).mulVec v =
      (-(α * paperConj q K α)⁻¹) • v

end Audit.A3454s15
