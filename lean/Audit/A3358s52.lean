import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s52

noncomputable def dotR {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ i, v i * w i

noncomputable def signVal (r : ℝ) : ℝ :=
  if 0 < r then 1 else if r < 0 then -1 else 0

noncomputable def corrVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (j : Fin m) : ℝ :=
  dotR (X j) (fun i => y i - mu i)

noncomputable def sval {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (j : Fin m) : ℝ :=
  signVal (corrVal X y mu j)

noncomputable def cHatVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) : ℝ :=
  Finset.fold max 0 (fun j => |corrVal X y mu j|) Finset.univ

noncomputable def activeSetVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => |corrVal X y mu j| = cHatVal X y mu)

noncomputable def gMat {n m : ℕ} (X : Fin m → Fin n → ℝ) (s : Fin m → ℝ) (A : Finset (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    if i ∈ A ∧ j ∈ A then
      dotR (fun t => s i * X i t) (fun t => s j * X j t)
    else if i = j then 1 else 0

noncomputable def aAval {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (A : Finset (Fin m)) : ℝ :=
  Real.sqrt ((∑ i ∈ A, ∑ j ∈ A, ((gMat X (sval X y mu) A)⁻¹) i j)⁻¹)

noncomputable def wVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ A then
    aAval X y mu A * ∑ l ∈ A, ((gMat X (sval X y mu) A)⁻¹) j l
  else 0

noncomputable def uVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (A : Finset (Fin m)) :
    Fin n → ℝ :=
  fun i => ∑ j ∈ A, wVal X y mu A j * (sval X y mu j * X j i)

noncomputable def aVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  dotR (X j) (uVal X y mu A)

noncomputable def gammaBarVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (A : Finset (Fin m)) : ℝ :=
  cHatVal X y mu / aAval X y mu A

noncomputable def gammaHatVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (A : Finset (Fin m)) : ℝ :=
  let C := cHatVal X y mu
  let AA := aAval X y mu A
  let cand :=
    ((Finset.univ \ A).image (fun j => (C - corrVal X y mu j) / (AA - aVal X y mu A j))) ∪
    ((Finset.univ \ A).image (fun j => (C + corrVal X y mu j) / (AA + aVal X y mu A j)))
  Finset.fold min (gammaBarVal X y mu A) id (cand.filter (fun r => 0 < r))

noncomputable def dVal {n m : ℕ} (X : Fin m → Fin n → ℝ) (y mu : Fin n → ℝ) (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  if j ∈ A then sval X y mu j * wVal X y mu A j else 0

noncomputable def xBeta {n m : ℕ} (X : Fin m → Fin n → ℝ) (beta : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X j i * beta j

noncomputable def r2Val {n m : ℕ} (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (beta : Fin m → ℝ) : ℝ :=
  1 - dotR (fun i => y i - xBeta X beta i) (fun i => y i - xBeta X beta i) / dotR y y

noncomputable def betaBarAt {n m : ℕ} (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ)
    (betaPrev : Fin m → ℝ) (muPrev : Fin n → ℝ) : Fin m → ℝ :=
  fun j => betaPrev j + gammaBarVal X y muPrev (activeSetVal X y muPrev) *
    dVal X y muPrev (activeSetVal X y muPrev) j

noncomputable def rhoAt {n m : ℕ} (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (muPrev : Fin n → ℝ) : ℝ :=
  gammaHatVal X y muPrev (activeSetVal X y muPrev) /
    gammaBarVal X y muPrev (activeSetVal X y muPrev)

noncomputable def LarsSequence {n m : ℕ} (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ)
    (betaSeq : ℕ → Fin m → ℝ) (muSeq : ℕ → Fin n → ℝ) : Prop :=
  betaSeq 0 = 0 ∧ muSeq 0 = 0 ∧
  ∀ k, 0 < k → k ≤ m →
    (∀ j, betaSeq k j = betaSeq (k - 1) j +
      gammaHatVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1))) *
      dVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1))) j) ∧
    (∀ i, muSeq k i = muSeq (k - 1) i +
      gammaHatVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1))) *
      uVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1))) i) ∧
    muSeq k = xBeta X (betaSeq k) ∧
    (activeSetVal X y (muSeq (k - 1))).card = k ∧
    (∀ j ∈ activeSetVal X y (muSeq (k - 1)),
      dotR (fun i => sval X y (muSeq (k - 1)) j * X j i)
        (uVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1)))) =
      aAval X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1)))) ∧
    dotR (uVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1))))
      (uVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1)))) = 1 ∧
    ∀ j ∈ activeSetVal X y (muSeq (k - 1)),
      dotR (X j) (fun i => y i - xBeta X (betaBarAt X y (betaSeq (k - 1)) (muSeq (k - 1))) i) = 0

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Fin n → ℝ) (y : Fin n → ℝ)
    (betaSeq : ℕ → Fin m → ℝ) (muSeq : ℕ → Fin n → ℝ),
    0 < m → 0 < n →
    (∑ i, y i = 0) →
    (∀ j, ∑ i, X j i = 0) →
    (∀ j, ∑ i, (X j i) ^ 2 = 1) →
    dotR y y ≠ 0 →
    LinearIndependent ℝ X →
    LarsSequence X y betaSeq muSeq →
    ∀ k, 0 < k → k ≤ m →
    aAval X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1))) ≠ 0 →
    gammaBarVal X y (muSeq (k - 1)) (activeSetVal X y (muSeq (k - 1))) ≠ 0 →
    rhoAt X y (muSeq (k - 1)) ≠ 0 →
    rhoAt X y (muSeq (k - 1)) ≠ 2 →
    r2Val X y (betaBarAt X y (betaSeq (k - 1)) (muSeq (k - 1))) - r2Val X y (betaSeq k) =
      (1 - (rhoAt X y (muSeq (k - 1))) ^ 2) /
        (rhoAt X y (muSeq (k - 1)) * (2 - rhoAt X y (muSeq (k - 1)))) *
      (r2Val X y (betaSeq k) - r2Val X y (betaSeq (k - 1)))

end Audit.A3358s52
