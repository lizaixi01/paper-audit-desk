import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s6

def valPos {k : ℕ} (v : Fin k → ℝ) (j : ℕ) : ℝ :=
  if h : j < k then v ⟨j, h⟩ else 0
noncomputable def posVol (k : ℕ) : MeasureTheory.Measure (Fin k → ℝ) :=
  (MeasureTheory.Measure.pi fun _ => MeasureTheory.volume).restrict {v | ∀ i, 0 < v i}
noncomputable def densP (N : ℕ) (γ : ℕ → ℝ) (y ty : Fin N → ℝ) : ℝ :=
  if (∀ i, 0 < y i) ∧ (∀ i, 0 < ty i) then
    (∏ i ∈ Finset.range (N - 1), Real.exp (-(valPos ty (i + 1) / valPos y i))) *
    (∏ j ∈ Finset.range N, (Real.Gamma (γ j))⁻¹ * (valPos y j / valPos ty j) ^ (γ j) *
      Real.exp (-(valPos y j / valPos ty j)) / valPos ty j)
  else 0
noncomputable def pMeas (N : ℕ) (γ : ℕ → ℝ) (y : Fin N → ℝ) : MeasureTheory.Measure (Fin N → ℝ) :=
  (posVol N).withDensity fun ty => ENNReal.ofReal (densP N γ y ty)
noncomputable def densL (m : ℕ) (θ : ℕ → ℝ) (y : Fin (m + 1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  if (∀ i, 0 < y i) ∧ (∀ i, 0 < x i) then
    (∏ ℓ ∈ Finset.range m, (valPos x ℓ / valPos y ℓ) ^ (θ m - θ ℓ)) *
    Real.exp (-(∑ ℓ ∈ Finset.range m, (valPos x ℓ / valPos y ℓ + valPos y (ℓ + 1) / valPos x ℓ))) *
    (∏ ℓ ∈ Finset.range m, (valPos x ℓ)⁻¹)
  else 0
noncomputable def lamMeas (m : ℕ) (θ : ℕ → ℝ) (y : Fin (m + 1) → ℝ) : MeasureTheory.Measure (Fin m → ℝ) :=
  (posVol m).withDensity fun x => ENNReal.ofReal (densL m θ y x)
noncomputable def phiL (m : ℕ) (x : Fin m → ℝ) (y : Fin (m + 1) → ℝ) (tx : Fin m → ℝ) (t : ℝ) : Fin (m + 1) → ℝ :=
  fun i =>
    if i.val = 0 then t
    else if i.val = m then
      (valPos y m * valPos y (m - 1) * valPos tx (m - 1)) /
        (valPos x (m - 1) * (valPos y (m - 1) + valPos tx (m - 1)))
    else
      (valPos y (i.val - 1) * valPos tx (i.val - 1) / valPos x (i.val - 1)) *
        ((valPos y i.val + valPos tx i.val) / (valPos y (i.val - 1) + valPos tx (i.val - 1)))
noncomputable def tMeas (m : ℕ) (a : ℝ) (y : Fin (m + 1) → ℝ) (tx : Fin m → ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun t =>
    ENNReal.ofReal (if 0 < t then
      (Real.Gamma a)⁻¹ * ((valPos y 0 + valPos tx 0) / t) ^ a *
        Real.exp (-((valPos y 0 + valPos tx 0) / t)) / t
    else 0)
noncomputable def lMeas (m : ℕ) (a : ℝ) (x : Fin m → ℝ) (y : Fin (m + 1) → ℝ) (tx : Fin m → ℝ) :
    MeasureTheory.Measure (Fin (m + 1) → ℝ) :=
  (tMeas m a y tx).map (phiL m x y tx)
noncomputable def rMeas (m : ℕ) (γ : ℕ → ℝ) (x : Fin m → ℝ) (y : Fin (m + 1) → ℝ) :
    MeasureTheory.Measure ((Fin m → ℝ) × (Fin (m + 1) → ℝ)) :=
  (pMeas m γ x).bind fun tx => (lMeas m (γ m) x y tx).map fun ty => (tx, ty)
noncomputable def lhsMeas (m : ℕ) (γ : ℕ → ℝ) (θ : ℕ → ℝ) (y : Fin (m + 1) → ℝ) :
    MeasureTheory.Measure ((Fin m → ℝ) × (Fin (m + 1) → ℝ)) :=
  (pMeas (m + 1) γ y).bind fun zN => (lamMeas m θ zN).map fun x => (x, zN)
noncomputable def rhsMeas (m : ℕ) (γ : ℕ → ℝ) (θ : ℕ → ℝ) (y : Fin (m + 1) → ℝ) :
    MeasureTheory.Measure ((Fin m → ℝ) × (Fin (m + 1) → ℝ)) :=
  (lamMeas m θ y).bind fun xh => rMeas m γ xh y
def claim_1 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (n : ℕ), 1 ≤ n → ∀ (hatθ : ℕ → ℝ) (θ : ℕ → ℝ),
    (∀ i j, 0 < hatθ i + θ j) → ∀ y : Fin (m + 1) → ℝ, (∀ i, 0 < y i) →
      lhsMeas m (fun j => hatθ n + θ j) θ y = rhsMeas m (fun j => hatθ n + θ j) θ y

end Audit.A3546s6
