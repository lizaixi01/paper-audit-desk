import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s6

def posSet (k : ℕ) : Set (Fin k → ℝ) :=
  {v | ∀ i : Fin k, 0 < v i}

noncomputable def pKer (k : ℕ) (γ : Fin k → ℝ) (y : Fin k → ℝ) :
    MeasureTheory.Measure (Fin k → ℝ) :=
  (MeasureTheory.volume.restrict (posSet k)).withDensity fun yt =>
    ENNReal.ofReal
      ((∏ i : Fin (k - 1),
          Real.exp (-(yt ⟨i.val + 1, by have := i.isLt; omega⟩ /
            y ⟨i.val, by have := i.isLt; omega⟩))) *
       ∏ j : Fin k,
         ((Real.Gamma (γ j))⁻¹ * (y j / yt j) ^ (γ j) *
           Real.exp (-(y j / yt j)) * (yt j)⁻¹))

noncomputable def lambdaKer (N : ℕ) (hN : 2 ≤ N) (θ : Fin N → ℝ) (y : Fin N → ℝ) :
    MeasureTheory.Measure (Fin (N - 1) → ℝ) :=
  (MeasureTheory.volume.restrict (posSet (N - 1))).withDensity fun x =>
    ENNReal.ofReal
      ((∏ l : Fin (N - 1),
          (x l / y ⟨l.val, by have := l.isLt; omega⟩) ^
            (θ ⟨N - 1, by omega⟩ - θ ⟨l.val, by have := l.isLt; omega⟩)) *
       Real.exp (-(∑ l : Fin (N - 1),
          (x l / y ⟨l.val, by have := l.isLt; omega⟩ +
           y ⟨l.val + 1, by have := l.isLt; omega⟩ / x l))) *
       ∏ l : Fin (N - 1), (x l)⁻¹)

noncomputable def lKer (N : ℕ) (hN : 2 ≤ N) (γN : ℝ) (x : Fin (N - 1) → ℝ)
    (y : Fin N → ℝ) (xt : Fin (N - 1) → ℝ) : MeasureTheory.Measure (Fin N → ℝ) :=
  let y1 := y ⟨0, by omega⟩
  let xt1 := xt ⟨0, by omega⟩
  let base : MeasureTheory.Measure ℝ :=
    (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t =>
      ENNReal.ofReal
        ((Real.Gamma γN)⁻¹ * ((y1 + xt1) / t) ^ γN *
          Real.exp (-((y1 + xt1) / t)) * t⁻¹)
  base.map fun t l =>
    if hl0 : l.val = 0 then t
    else if hl : l.val < N - 1 then
      (y ⟨l.val - 1, by omega⟩ * xt ⟨l.val - 1, by omega⟩ / x ⟨l.val - 1, by omega⟩) *
        ((y l + xt ⟨l.val, hl⟩) / (y ⟨l.val - 1, by omega⟩ + xt ⟨l.val - 1, by omega⟩))
    else
      (y ⟨N - 1, by omega⟩ * y ⟨N - 2, by omega⟩ * xt ⟨N - 2, by omega⟩) /
        (x ⟨N - 2, by omega⟩ * (y ⟨N - 2, by omega⟩ + xt ⟨N - 2, by omega⟩))

noncomputable def rKer (N : ℕ) (hN : 2 ≤ N) (γ : Fin N → ℝ)
    (x : Fin (N - 1) → ℝ) (y : Fin N → ℝ) :
    MeasureTheory.Measure ((Fin (N - 1) → ℝ) × (Fin N → ℝ)) :=
  (pKer (N - 1) (fun j => γ ⟨j.val, by have := j.isLt; omega⟩) x).bind fun xt =>
    (lKer N hN (γ ⟨N - 1, by omega⟩) x y xt).map fun yt => (xt, yt)

def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N) (θ : Fin N → ℝ) (θHat : ℕ → ℝ),
    (∀ i : ℕ, 1 ≤ i → ∀ j : Fin N, 0 < θHat i + θ j) →
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (y : Fin N → ℝ), (∀ j : Fin N, 0 < y j) →
      let γ : Fin N → ℝ := fun j => θHat n + θ j
      (pKer N γ y).bind (fun zN => (lambdaKer N hN θ zN).map fun zNm1 => (zNm1, zN)) =
        (lambdaKer N hN θ y).bind fun xHat => rKer N hN γ xHat y

end Audit.A3546s6
