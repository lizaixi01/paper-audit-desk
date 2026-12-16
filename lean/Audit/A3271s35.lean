import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s35

noncomputable def prediction {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (β : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j, β j • X j

noncomputable def signedCols {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) : A → EuclideanSpace ℝ (Fin n) :=
  fun j => s j.val • X j.val

noncomputable def gramA {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) : Matrix A A ℝ :=
  fun i j => inner ℝ (signedCols X s A i) (signedCols X s A j)

noncomputable def gramAinvOne {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) : A → ℝ :=
  (gramA X s A)⁻¹.mulVec (fun _ => 1)

noncomputable def scaleA {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  (∑ i : A, gramAinvOne X s A i) ^ (-(1 / 2 : ℝ))

noncomputable def weightsA {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) : A → ℝ :=
  fun i => scaleA X s A * gramAinvOne X s A i

noncomputable def equiangularVec {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : A, weightsA X s A i • signedCols X s A i

noncomputable def innerProdA {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) : Fin m → ℝ :=
  fun j => inner ℝ (X j) (equiangularVec X s A)

noncomputable def stepCandidates {m : ℕ} (A : Finset (Fin m)) (c : Fin m → ℝ)
    (C aA : ℝ) (a : Fin m → ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∃ j, j ∉ A ∧
    ((aA - a j ≠ 0 ∧ r = (C - c j) / (aA - a j)) ∨
     (aA + a j ≠ 0 ∧ r = (C + c j) / (aA + a j)))}

noncomputable def gammaHatDef {m : ℕ} (A : Finset (Fin m)) (c : Fin m → ℝ)
    (C aA : ℝ) (a : Fin m → ℝ) : ℝ :=
  sInf (stepCandidates A c C aA a)

noncomputable def gammaBarDef (C aA : ℝ) : ℝ := C / aA

noncomputable def activeBeta {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) (v : A → ℝ) : Fin m → ℝ :=
  fun j => if h : j ∈ A then s j * v ⟨j, h⟩ else 0

noncomputable def olsFitA {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (A : Finset (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : A, ((gramA X s A)⁻¹.mulVec
    (fun j : A => inner ℝ (signedCols X s A j) y)) i • signedCols X s A i

noncomputable def fullOlsBeta {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (s : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  activeBeta X s Finset.univ
    ((gramA X s Finset.univ)⁻¹.mulVec
      (fun j : (Finset.univ : Finset (Fin m)) => inner ℝ (signedCols X s Finset.univ j) y))

def claim_1 : Prop :=
  ∀ (n m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (hmeans : (∑ i, y i = 0) ∧ (∀ j, ∑ i, (X j) i = 0))
    (hunit : ∀ j, ‖X j‖ = 1)
    (hindep : LinearIndependent ℝ X)
    (Aprev A : Finset (Fin m)) (hAprev : Aprev ⊆ A)
    (hcardprev : Aprev.card = k - 1) (hcard : A.card = k)
    (muPrev : EuclideanSpace ℝ (Fin n))
    (hmuPrev : muPrev ∈ Submodule.span ℝ (Set.range (fun j : Aprev => X j.val)))
    (c : Fin m → ℝ) (hc : ∀ j, c j = inner ℝ (X j) (y - muPrev))
    (C : ℝ) (hC : C = sSup ((fun j => |c j|) '' Set.univ))
    (hactive : A = {j | |c j| = C})
    (s : Fin m → ℝ) (hs : ∀ j ∈ A, s j = Real.sign (c j))
    (hCpos : 0 < C)
    (hgeneric : ∃ j, j ∉ A ∧ C * innerProdA X s A j ≠ scaleA X s A * c j)
    (gammaHat : ℝ)
    (hgamma : if h : k = m then gammaHat = gammaBarDef C (scaleA X s A)
      else gammaHat = gammaHatDef A c C (scaleA X s A) (innerProdA X s A))
    (betaPrev : Fin m → ℝ) (hbetaPrev : ∀ j, j ∉ Aprev → betaPrev j = 0)
    (hmuPrevBeta : muPrev = prediction X betaPrev)
    (betaHat : Fin m → ℝ)
    (hbetaHat : betaHat = betaPrev +
      gammaHat • activeBeta X s A (weightsA X s A))
    (muHat : EuclideanSpace ℝ (Fin n)) (hmuHat : muHat = prediction X betaHat),
    (k < m →
      muHat - muPrev =
        (gammaHat / gammaBarDef C (scaleA X s A)) • (olsFitA X s A y - muPrev) ∧
      gammaHat < gammaBarDef C (scaleA X s A) ∧
      ‖muHat - muPrev‖ < ‖olsFitA X s A y - muPrev‖) ∧
    (k = m →
      gammaHat = gammaBarDef C (scaleA X s A) ∧
      muHat = olsFitA X s Finset.univ y ∧
      betaHat = fullOlsBeta X s y)

end Audit.A3271s35
