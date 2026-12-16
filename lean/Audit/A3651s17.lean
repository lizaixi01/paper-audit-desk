import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s17

noncomputable def dotR {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  ∑ i, a i * b i

noncomputable def sgnR (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

noncomputable def corrR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) (j : Fin m) : ℝ :=
  dotR (X j) (fun i => y i - mu i)

noncomputable def chatR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) : ℝ :=
  let s := Finset.univ.image (fun j => |corrR X y mu j|)
  if h : s.Nonempty then s.max' h else 0

noncomputable def activeSetR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => |corrR X y mu j| = chatR X y mu)

noncomputable def signedCovR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) (j : Fin m) : Fin n → ℝ :=
  fun i => sgnR (corrR X y mu j) * X j i

noncomputable def gramR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) (A : Finset (Fin m)) : Matrix A A ℝ :=
  Matrix.of (fun a b => dotR (signedCovR X y mu a.1) (signedCovR X y mu b.1))

noncomputable def onesR {m : ℕ} (A : Finset (Fin m)) : A → ℝ :=
  fun _ => 1

noncomputable def acoefR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) (A : Finset (Fin m)) : ℝ :=
  (Real.sqrt (dotR (onesR A) (Matrix.mulVec (gramR X y mu A)⁻¹ (onesR A))))⁻¹

noncomputable def wvecR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) (A : Finset (Fin m)) : A → ℝ :=
  fun a => acoefR X y mu A *
    (Matrix.mulVec (gramR X y mu A)⁻¹ (onesR A)) a

noncomputable def equiUR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) (A : Finset (Fin m)) : Fin n → ℝ :=
  ∑ a : A, wvecR X y mu A a • signedCovR X y mu a.1

noncomputable def candR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) : Finset ℝ :=
  let A := activeSetR X y mu
  let u := equiUR X y mu A
  let base :=
    ((Finset.univ \ A).image
      (fun j => (chatR X y mu - corrR X y mu j) /
        (acoefR X y mu A - dotR (X j) u))) ∪
    ((Finset.univ \ A).image
      (fun j => (chatR X y mu + corrR X y mu j) /
        (acoefR X y mu A + dotR (X j) u)))
  base.filter (fun t => 0 < t)

noncomputable def gammaHatR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) : ℝ :=
  let s := candR X y mu
  let A := activeSetR X y mu
  if h : s.Nonempty then s.min' h else chatR X y mu / acoefR X y mu A

noncomputable def muStepR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y mu : Fin n → ℝ) : Fin n → ℝ :=
  fun i => mu i +
    gammaHatR X y mu * equiUR X y mu (activeSetR X y mu) i

noncomputable def muHatR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => muStepR X y (muHatR X y k)

noncomputable def activeAtR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (y : Fin n → ℝ) (k : ℕ) : Finset (Fin m) :=
  activeSetR X y (muHatR X y k)

def standardizedR {n m : ℕ} (X : Fin m → Fin n → ℝ) : Prop :=
  (∀ j, ∑ i, X j i = 0) ∧
  (∀ j, ∑ i, (X j i) ^ 2 = 1)

def locallyFixedR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (k : ℕ) (y : Fin n → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ),
    IsOpen U ∧ y ∈ U ∧
    ∀ y' ∈ U, activeAtR X y' k = activeAtR X y k

def locallyLinearR {n m : ℕ} (X : Fin m → Fin n → ℝ)
    (k : ℕ) (y : Fin n → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ),
    IsOpen U ∧ y ∈ U ∧
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      ∀ y' ∈ U, muHatR X y' k = Matrix.mulVec M y'

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Fin n → ℝ),
    0 < n → 0 < m → standardizedR X → LinearIndependent ℝ X →
    ∃ G : ℕ → Set (Fin n → ℝ),
      (∀ k, k ≤ m →
        IsOpen (G k) ∧
        MeasureTheory.volume (G k)ᶜ = 0 ∧
        ∀ y ∈ G k,
          (∑ i, y i = 0) ∧
          locallyFixedR X k y ∧
          locallyFixedR X (k + 1) y ∧
          activeAtR X y k ⊆ activeAtR X y (k + 1) ∧
          (activeAtR X y (k + 1)).card = (activeAtR X y k).card + 1 ∧
          locallyLinearR X k y) ∧
      ∀ k, G (k + 1) ⊆ G k

end Audit.A3651s17
