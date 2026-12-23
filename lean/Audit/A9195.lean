import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9195

def codeOfMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i => G i))

noncomputable def rootPolynomial {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) (I : Finset (Fin n)) : Polynomial F :=
  ∏ i ∈ I, (Polynomial.X - Polynomial.C (alpha i))

noncomputable def coefficientC {F : Type*} [Field F] {n k : ℕ}
    (alpha : Fin n → F) (I : Finset (Fin n)) (j : ℕ) : F :=
  if h : j ≤ k then (rootPolynomial alpha I).coeff (k - j) else 0

noncomputable def betaVector {F : Type*} [Field F] {n k : ℕ}
    (alpha : Fin n → F) (I : Finset (Fin n)) (t : ℕ) : Fin (t + 1) → F :=
  fun r => coefficientC (k := k) alpha I (t + 1 - r.val)

noncomputable def toeplitzMatrix {F : Type*} [Field F] {n k : ℕ}
    (alpha : Fin n → F) (I : Finset (Fin n)) (t : ℕ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) F :=
  fun r s =>
    if r.val = s.val then 1
    else if s.val < r.val then coefficientC (k := k) alpha I (r.val - s.val) else 0

def gammaVector {F : Type*} [Field F] (t : ℕ) : Fin (t + 1) → F :=
  fun s => if s.val = 0 then 1 else 0

noncomputable def betaAGamma {F : Type*} [Field F] {n k : ℕ} [Fintype F]
    (alpha : Fin n → F) (I : Finset (Fin n)) (t : ℕ) : F :=
  ∑ r : Fin (t + 1), ∑ s : Fin (t + 1),
    betaVector (k := k) alpha I t r * (toeplitzMatrix (k := k) alpha I t)⁻¹ r s * gammaVector t s

def twistedGeneratorGeneral {F : Type*} [Field F] {n k ell : ℕ}
    (alpha v : Fin n → F) (eta : Fin (ell + 1) → F) : Matrix (Fin k) (Fin n) F :=
  fun i j => v j * if i.val = k - 1 then
    alpha j ^ (k - 1) + ∑ t : Fin (ell + 1), eta t * alpha j ^ (k + t.val)
  else alpha j ^ i.val

def IsNMDSMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  (∀ S : Finset (Fin n), S.card = k - 1 →
    LinearIndependent F (fun j : S => fun i => G i j.1)) ∧
  (∃ S : Finset (Fin n), S.card = k ∧
    ¬ LinearIndependent F (fun j : S => fun i => G i j.1)) ∧
  (∀ J : Finset (Fin n), J.card = k + 1 →
    ∃ S : Finset (Fin n), S ⊆ J ∧ S.card = k ∧
      LinearIndependent F (fun j : S => fun i => G i j.1))

def omegaSet {F : Type*} [Field F] [Fintype F] {n k ell : ℕ}
    (alpha : Fin n → F) : Set (Fin (ell + 1) → F) :=
  {eta | eta ≠ 0 ∧ ∀ I : Finset (Fin n), I.card = k →
    1 - ∑ t : Fin (ell + 1), eta t * betaAGamma (k := k) alpha I t ≠ 0}

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = p ^ m →
    ∀ (n k ell : ℕ) (alpha v : Fin n → F)
      (eta : Fin (ell + 1) → F),
      2 ≤ k → k ≤ n → ell ≤ n - k - 1 →
      (∀ i j : Fin n, i ≠ j → alpha i ≠ alpha j) →
      (∀ i : Fin n, v i ≠ 0) → eta ≠ 0 →
      IsNMDSMatrix (twistedGeneratorGeneral (n := n) (k := k) (ell := ell)
        alpha v eta) ↔
      (eta ∉ omegaSet (n := n) (k := k) (ell := ell) alpha ∧
        ∀ J : Finset (Fin n), J.card = k + 1 →
          ∃ I : Finset (Fin n), I ⊆ J ∧ I.card = k ∧
            1 - ∑ t : Fin (ell + 1), eta t * betaAGamma (k := k) alpha I t ≠ 0)

end Audit.A9195
