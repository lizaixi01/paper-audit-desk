import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s39

open Finset

noncomputable def suppVec {k : ℕ} {K : Type*} [Zero K] (v : Fin k → K) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def wtVec {k : ℕ} {K : Type*} [Zero K] (v : Fin k → K) : ℕ :=
  (suppVec v).card

noncomputable def stdVec {k : ℕ} {K : Type*} [Zero K] [One K] (i : Fin k) : Fin k → K :=
  fun j => if j = i then 1 else 0

-- Definition (Locality): loc(c_i) is the smallest integer r for which there exists
-- R ⊆ C of cardinality r such that c_i = ∑_{j ∈ R} λ_j c_j.
noncomputable def locOf {k : ℕ} {K : Type*} [Field K] (C : Finset (Fin k → K))
    (x : Fin k → K) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin k → K), R ⊆ C ∧ R.card = r ∧
    ∃ mu : (Fin k → K) → K, ∀ t, x t = ∑ j ∈ R, mu j * j t}

def claim_1 : Prop :=
  ∀ (k d r n : ℕ) (K : Type) (_ : Field K) (_ : DecidableEq K),
    r ∣ k →
    r < k →
    d < r + 3 →
    n = k + k / r + d - 2 →
    ∀ (Cp Cpp : Finset (Fin k → K)),
      Cp.card = k / r →
      (∀ v ∈ Cp, wtVec v = r) →
      (∀ v ∈ Cp, ∀ w ∈ Cp, v ≠ w → Disjoint (suppVec v) (suppVec w)) →
      Cp.biUnion suppVec = Finset.univ →
      Cpp.card = d - 2 →
      (∀ v ∈ Cpp, wtVec v = k) →
      let C : Finset (Fin k → K) := Finset.univ.image stdVec ∪ Cp ∪ Cpp
      C.card = n →
      ∀ x ∈ Cpp,
        ∃ L : Finset (Fin k → K),
          L.card = locOf C x ∧ ∀ t, x t = ∑ i ∈ L, i t

end Audit.A3806s39
