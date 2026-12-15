import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s18

open Polynomial in
noncomputable def paperGRSset {K : Type*} [Field K] (n k : ℕ) (γ w : Fin n → K) :
    Set (Fin n → K) :=
  {v | ∃ f : Polynomial K, f.degree < (k : WithBot ℕ) ∧
    ∀ i : Fin n, v i = γ i * f.eval (w i)}

noncomputable def paperGRS {K : Type*} [Field K] (n k : ℕ) (γ w : Fin n → K) :
    Submodule K (Fin n → K) :=
  Submodule.span K (paperGRSset n k γ w)

noncomputable def paperHermForm {K : Type*} [Field K] (q m : ℕ) (v w : Fin m → K) : K :=
  ∑ i : Fin m, v i * (w i) ^ q

noncomputable def paperHermDual {K : Type*} [Field K] (q m : ℕ)
    (C : Submodule K (Fin m → K)) : Submodule K (Fin m → K) :=
  LinearMap.ker (LinearMap.pi (fun w : C =>
    ∑ i : Fin m, ((w.1 i) ^ q) • (LinearMap.proj i)))

noncomputable def paperHullh {K : Type*} [Field K] (q m : ℕ)
    (C : Submodule K (Fin m → K)) : Submodule K (Fin m → K) :=
  C ⊓ paperHermDual q m C

noncomputable def paperMinDist {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (C : Submodule K (Fin m → K)) : ℕ :=
  sInf {t : ℕ | ∃ v ∈ C, v ≠ 0 ∧ t = (Finset.univ.filter (fun i => v i ≠ 0)).card}

noncomputable def paperIsMDSCode {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (C : Submodule K (Fin m → K)) (k d : ℕ) : Prop :=
  Module.finrank K C = k ∧ paperMinDist C = d ∧ d = m - k + 1

noncomputable def paperEAQECC (q n k d c : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K),
    Fintype.card K = q ^ 2 ∧
    ∃ C : Submodule K (Fin n → K),
      paperMinDist C = d ∧
      c = n - Module.finrank K C - Module.finrank K (paperHullh q n C) ∧
      k = 2 * Module.finrank K C - n + c

noncomputable def paperMDSEAQECC (q n k d c : ℕ) : Prop :=
  paperEAQECC q n k d c ∧ c ≤ n - 1 ∧ n + c - k = 2 * (d - 1)

noncomputable def claim_1 : Prop :=
  ∀ (q : ℕ) (_ : 2 < q) (_ : ∃ p t : ℕ, p.Prime ∧ 1 ≤ t ∧ q = p ^ t)
    (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
    (_ : Fintype.card K = q ^ 2)
    (n : ℕ) (_ : ∃ r : ℕ, 1 ≤ r ∧ r ≤ q + 1 ∧ Nat.gcd n q = 1 ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1))
    (k : ℕ) (_ : 1 ≤ k) (_ : k < q - 1),
    ∃ γ w : Fin n → K,
      (∀ i : Fin n, γ i ≠ 0) ∧
      (∀ i j : Fin n, i ≠ j → w i ≠ w j) ∧
      paperIsMDSCode (paperGRS n k γ w) k (n - k + 1) ∧
      ∃ β v : Fin n → K,
        (∀ i : Fin n, β i ≠ 0) ∧
        (∀ i j : Fin n, i ≠ j → v i ≠ v j) ∧
        paperIsMDSCode (paperGRS n (n - k) β v) (n - k) (k + 1) ∧
        Module.finrank K (paperHullh q n (paperGRS n k γ w)) = k - 1 ∧
        paperMDSEAQECC q n 1 (n - k + 1) (n - 2 * k + 1) ∧
        paperMDSEAQECC q n (n - 2 * k + 1) (k + 1) 1

end Audit.A3104s18
