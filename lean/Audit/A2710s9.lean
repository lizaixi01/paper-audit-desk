import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s9

open scoped BigOperators

noncomputable def vecSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i

noncomputable def supNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  iSup (fun i : Fin n => |x i|)

noncomputable def matSupNorm {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  iSup (fun i : Fin n => iSup (fun j : Fin n => |C i j|))

noncomputable def rowSum {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, Real.exp ((u i + v j - C i j) / η)

noncomputable def colSum {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, Real.exp ((u i + v j - C i j) / η)

noncomputable def totalMass {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Real.exp ((u i + v j - C i j) / η)

noncomputable def dualObjective {n : ℕ} (η τ : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, ∑ j : Fin n,
      Real.exp ((u i + v j - C i j) / η)) +
    τ * (∑ i : Fin n, Real.exp (-(u i / τ)) * A i) +
    τ * (∑ j : Fin n, Real.exp (-(v j / τ)) * B j)

noncomputable def IsDualOptimal {n : ℕ} (η τ : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) : Prop :=
  ∀ (u' v' : Fin n → ℝ),
    dualObjective η τ A B C u v ≤ dualObjective η τ A B C u' v'

noncomputable def quantityS (n : ℕ) (α β : ℝ) : ℝ :=
  (α + β) / 2 + (1 / 2 : ℝ) + 1 / (4 * Real.log (n : ℝ))

noncomputable def quantityT (n : ℕ) (α β : ℝ) : ℝ :=
  ((α + β) / 2) *
      (Real.log ((α + β) / 2) + 2 * Real.log (n : ℝ) - 1) +
    Real.log (n : ℝ) + (5 / 2 : ℝ)

noncomputable def quantityU (n : ℕ) (α β τ ε : ℝ) : ℝ :=
  max (quantityS n α β + quantityT n α β)
    (max (2 * ε)
      (max (4 * ε * Real.log (n : ℝ) / τ)
        (4 * ε * (α + β) * Real.log (n : ℝ) / τ)))

noncomputable def quantityR (n : ℕ) (η : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) : ℝ :=
  max (supNorm (fun i : Fin n => Real.log (A i)))
      (supNorm (fun i : Fin n => Real.log (B i))) +
    max (Real.log (n : ℝ))
      ((1 / η) * matSupNorm C - Real.log (n : ℝ))

noncomputable def quantityLambda (η τ R : ℝ) (k : ℕ) : ℝ :=
  τ * (τ / (τ + η)) ^ k * R

noncomputable def uvSeq (n : ℕ) (η τ : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (fun _ : Fin n => (0 : ℝ), fun _ : Fin n => (0 : ℝ))
  | k + 1 =>
      let uv := uvSeq n η τ A B C k
      let u : Fin n → ℝ := uv.1
      let v : Fin n → ℝ := uv.2
      let a : Fin n → ℝ := fun i : Fin n => rowSum η C u v i
      let b : Fin n → ℝ := fun j : Fin n => colSum η C u v j
      if k % 2 = 0 then
        ((fun i : Fin n =>
            (u i / η + Real.log (A i) - Real.log (a i)) *
              ((η * τ) / (η + τ))), v)
      else
        (u, (fun j : Fin n =>
            (v j / η + Real.log (B j) - Real.log (b j)) *
              ((η * τ) / (η + τ))))

noncomputable def uSeq (n : ℕ) (η τ : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (uvSeq n η τ A B C k).1

noncomputable def vSeq (n : ℕ) (η τ : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (uvSeq n η τ A B C k).2

noncomputable def xSeq (n : ℕ) (η τ : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (k : ℕ) : ℝ :=
  totalMass η C (uSeq n η τ A B C k) (vSeq n η τ A B C k)

noncomputable def xStarVal (n : ℕ) (η : ℝ)
    (C : Fin n → Fin n → ℝ) (uStar vStar : Fin n → ℝ) : ℝ :=
  totalMass η C uStar vStar

noncomputable def deltaSeq (n : ℕ) (η τ : ℝ)
    (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (uStar vStar : Fin n → ℝ) (k : ℕ) : ℝ :=
  max (supNorm (fun i : Fin n =>
        uSeq n η τ A B C k i - uStar i))
      (supNorm (fun j : Fin n =>
        vSeq n η τ A B C k j - vStar j))

noncomputable def SOf {n : ℕ} (A B : Fin n → ℝ) : ℝ :=
  quantityS n (vecSum A) (vecSum B)

noncomputable def UOf {n : ℕ} (A B : Fin n → ℝ) (τ ε : ℝ) : ℝ :=
  quantityU n (vecSum A) (vecSum B) τ ε

noncomputable def etaOf {n : ℕ} (A B : Fin n → ℝ) (τ ε : ℝ) : ℝ :=
  ε / UOf A B τ ε

noncomputable def ROf {n : ℕ} (A B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (τ ε : ℝ) : ℝ :=
  quantityR n (etaOf A B τ ε) A B C

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (τ ε : ℝ) (k : ℕ),
    (∀ i : Fin n, 0 < A i) →
    (∀ j : Fin n, 0 < B j) →
    0 < vecSum A →
    0 < vecSum B →
    0 < τ →
    0 < ε →
    (∀ i j : Fin n, 0 ≤ C i j) →
    ∀ (uStar vStar : Fin n → ℝ),
      IsDualOptimal (etaOf A B τ ε) τ A B C uStar vStar →
      (k : ℝ) ≥ 1 + (τ * UOf A B τ ε / ε + 1) *
        (Real.log (8 * etaOf A B τ ε * ROf A B C τ ε) +
          Real.log (τ * (τ + 1)) +
          3 * Real.log (UOf A B τ ε / ε)) →
      (quantityLambda (etaOf A B τ ε) τ (ROf A B C τ ε) (k - 1) ≤
          (etaOf A B τ ε) ^ 2 / (8 * (τ + 1))) ∧
      (|xSeq n (etaOf A B τ ε) τ A B C k -
          xStarVal n (etaOf A B τ ε) C uStar vStar| ≤
        (3 / etaOf A B τ ε) *
          deltaSeq n (etaOf A B τ ε) τ A B C uStar vStar k *
          min (xStarVal n (etaOf A B τ ε) C uStar vStar)
            (xSeq n (etaOf A B τ ε) τ A B C k)) ∧
      (xSeq n (etaOf A B τ ε) τ A B C k ≤ SOf A B)

end Audit.A2710s9
