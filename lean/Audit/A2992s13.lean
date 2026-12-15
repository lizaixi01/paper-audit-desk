import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s13

open Classical in
noncomputable def hConj (q : ℕ) (K : Type) [Field K] (a : K) : K := a ^ q

noncomputable def hConjVec (q : ℕ) (K : Type) [Field K] (n : ℕ) (v : Fin n → K) : Fin n → K :=
  fun i => hConj q K (v i)

noncomputable def hermInner (q : ℕ) (K : Type) [Field K] [Fintype K] (n : ℕ)
    (v w : Fin n → K) : K :=
  ∑ i : Fin n, v i * hConj q K (w i)

noncomputable def hermDualSet (q : ℕ) (K : Type) [Field K] [Fintype K] (n : ℕ)
    (C : Submodule K (Fin n → K)) : Set (Fin n → K) :=
  {v : Fin n → K | ∀ w ∈ C, hermInner q K n v w = 0}

noncomputable def hermDual (q : ℕ) (K : Type) [Field K] [Fintype K] (n : ℕ)
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  Submodule.span K (hermDualSet q K n C)

noncomputable def hermHullDim (q : ℕ) (K : Type) [Field K] [Fintype K] (n : ℕ)
    (C : Submodule K (Fin n → K)) : ℕ :=
  Module.finrank K (Submodule.span K ((C : Set (Fin n → K)) ∩ hermDualSet q K n C))

open Classical in
noncomputable def hammingWeight (K : Type) [Field K] (n : ℕ) (v : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card

noncomputable def minDist (K : Type) [Field K] (n : ℕ)
    (C : Submodule K (Fin n → K)) : ℕ :=
  sInf {d : ℕ | ∃ v ∈ C, v ≠ 0 ∧ hammingWeight K n v = d}

noncomputable def grsCode (K : Type) [Field K] (n k : ℕ) (γ w : Fin n → K) :
    Submodule K (Fin n → K) :=
  Submodule.span K {v : Fin n → K |
    ∃ f : Polynomial K, f.degree < (k : WithBot ℕ) ∧
      ∀ i : Fin n, v i = γ i * f.eval (w i)}

noncomputable def conjTranspose (q : ℕ) (K : Type) [Field K] (a b : ℕ)
    (M : Matrix (Fin a) (Fin b) K) : Matrix (Fin b) (Fin a) K :=
  fun j i => hConj q K (M i j)

noncomputable def parityCheckOf (K : Type) [Field K] [Fintype K] (n r : ℕ)
    (H : Matrix (Fin r) (Fin n) K) (C : Submodule K (Fin n → K)) : Prop :=
  (∀ i : Fin r, (H i) ∈ hermDualSet 1 K n C) ∧
    Module.finrank K C + r = n ∧
    LinearIndependent K (fun i : Fin r => H i)

noncomputable def eaqeccFromHermitian (q n k d c : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K),
    Fintype.card K = q ^ 2 ∧
    ∃ (r : ℕ) (C : Submodule K (Fin n → K)) (H : Matrix (Fin r) (Fin n) K),
      Module.finrank K C + r = n ∧
      minDist K n C = d ∧
      parityCheckOf K n r H C ∧
      c = Matrix.rank (H * conjTranspose q K r n H) ∧
      (k : ℤ) = 2 * (Module.finrank K C : ℤ) - (n : ℤ) + (c : ℤ)

def isMDSEAQECC (q n k d c : ℕ) : Prop :=
  eaqeccFromHermitian q n k d c ∧ (n : ℤ) + (c : ℤ) - (k : ℤ) = 2 * ((d : ℤ) - 1)

noncomputable def gMatrix (K : Type) [Field K] (n k : ℕ) (β v : Fin n → K) :
    Matrix (Fin (n - k)) (Fin n) K :=
  fun j i => β i * (v i) ^ (j : ℕ)

noncomputable def xVec (K : Type) [Field K] (n k : ℕ) (β v : Fin n → K) : Fin n → K :=
  fun i => β i * (v i) ^ (n - k)

noncomputable def hPrime (q : ℕ) (K : Type) [Field K] (n k : ℕ) (β v : Fin n → K)
    (α : K) : Matrix (Fin (n - k + 1)) (Fin (n + 1)) K :=
  fun r c =>
    if hr : (r : ℕ) < n - k then
      Fin.cases (0 : K) (gMatrix K n k β v ⟨r, hr⟩) c
    else
      Fin.cases α (xVec K n k β v) c

def claim_1 : Prop :=
  ∀ (q : ℕ) (_ : 2 < q) (_ : IsPrimePow q) (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ q ^ 2)
    (K : Type) (_ : Field K) (_ : Fintype K) (_ : Fintype.card K = q ^ 2)
    (k : ℕ) (C : Submodule K (Fin n → K))
    (_ : ∃ γ w : Fin n → K, (∀ i, γ i ≠ 0) ∧ Function.Injective w ∧
        C = grsCode K n k γ w)
    (_ : Module.finrank K C = k) (_ : minDist K n C = n - k + 1)
    (_ : hermDualSet q K n C ⊆ (C : Set (Fin n → K))),
    ∃ β v : Fin n → K,
      (∀ i, β i ≠ 0) ∧ Function.Injective v ∧
      Submodule.span K (Set.range (gMatrix K n k β v)) = hermDual q K n C ∧
      ∀ α : K, α ≠ 0 →
        α ^ (q + 1) ≠ -(hermInner q K n (xVec K n k β v) (xVec K n k β v)) →
        (∃ D : Submodule K (Fin (n + 1) → K),
          parityCheckOf K (n + 1) (n - k + 1) (hPrime q K n k β v α) D ∧
          Module.finrank K D = k ∧ minDist K (n + 1) D = n - k + 2 ∧
          minDist K (n + 1) D = (n + 1) - k + 1 ∧
          Matrix.rank (hPrime q K n k β v α *
            conjTranspose q K (n - k + 1) (n + 1) (hPrime q K n k β v α)) = 1) ∧
        isMDSEAQECC q (n + 1) (2 * k - n) (n - k + 2) 1 ∧
        isMDSEAQECC q (n + 1) 1 (k + 1) (2 * k - n - 1)

end Audit.A2992s13
