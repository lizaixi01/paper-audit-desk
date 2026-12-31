import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s48

noncomputable def c (d : ℕ) : ℝ :=
  Real.rpow Real.pi ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def complexNormSq (z : ℂ) : ℝ :=
  z.re ^ 2 + z.im ^ 2

noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ))

noncomputable def xi (p q n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → EuclideanSpace ℝ (Fin q))
    (t : EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  (Finset.univ.sum (fun k : Fin n =>
      phase (inner ℝ t (X k) + inner ℝ s (Y k)))) / (n : ℂ) -
    ((Finset.univ.sum (fun k : Fin n =>
        phase (inner ℝ t (X k)))) / (n : ℂ)) *
      ((Finset.univ.sum (fun k : Fin n =>
        phase (inner ℝ s (Y k)))) / (n : ℂ))

noncomputable def da (p n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (k l : Fin n) : ℝ :=
  ‖X k - X l‖

noncomputable def db (q n : ℕ)
    (Y : Fin n → EuclideanSpace ℝ (Fin q)) (k l : Fin n) : ℝ :=
  ‖Y k - Y l‖

noncomputable def arow (p n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin n) : ℝ :=
  (Finset.univ.sum (fun l : Fin n => da p n X k l)) / (n : ℝ)

noncomputable def acol (p n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (l : Fin n) : ℝ :=
  (Finset.univ.sum (fun k : Fin n => da p n X k l)) / (n : ℝ)

noncomputable def aall (p n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  (Finset.univ.sum (fun k : Fin n =>
      Finset.univ.sum (fun l : Fin n => da p n X k l))) / (n : ℝ) ^ 2

noncomputable def brow (q n : ℕ)
    (Y : Fin n → EuclideanSpace ℝ (Fin q)) (k : Fin n) : ℝ :=
  (Finset.univ.sum (fun l : Fin n => db q n Y k l)) / (n : ℝ)

noncomputable def bcol (q n : ℕ)
    (Y : Fin n → EuclideanSpace ℝ (Fin q)) (l : Fin n) : ℝ :=
  (Finset.univ.sum (fun k : Fin n => db q n Y k l)) / (n : ℝ)

noncomputable def ball (q n : ℕ)
    (Y : Fin n → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (Finset.univ.sum (fun k : Fin n =>
      Finset.univ.sum (fun l : Fin n => db q n Y k l))) / (n : ℝ) ^ 2

noncomputable def Aentry (p n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (k l : Fin n) : ℝ :=
  da p n X k l - arow p n X k - acol p n X l + aall p n X

noncomputable def Bentry (q n : ℕ)
    (Y : Fin n → EuclideanSpace ℝ (Fin q)) (k l : Fin n) : ℝ :=
  db q n Y k l - brow q n Y k - bcol q n Y l + ball q n Y

noncomputable def Vn2 (p q n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (Finset.univ.sum (fun k : Fin n =>
      Finset.univ.sum (fun l : Fin n =>
        Aentry p n X k l * Bentry q n Y k l))) / (n : ℝ) ^ 2

noncomputable def omegaMeasure (p q : ℕ) :
    MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
  MeasureTheory.Measure.prod
    (MeasureTheory.volume :
      MeasureTheory.Measure (EuclideanSpace ℝ (Fin p)))
    (MeasureTheory.volume :
      MeasureTheory.Measure (EuclideanSpace ℝ (Fin q)))

noncomputable def omegaIntegrand (p q n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → EuclideanSpace ℝ (Fin q))
    (u : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : ℝ :=
  complexNormSq (xi p q n X Y u.1 u.2) /
    (c p * c q * ‖u.1‖ ^ (p + 1) * ‖u.2‖ ^ (q + 1))

noncomputable def restrictedIntegral (p q n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → EuclideanSpace ℝ (Fin q))
    (S : Set (EuclideanSpace ℝ (Fin p) ×
      EuclideanSpace ℝ (Fin q))) : ℝ :=
  MeasureTheory.integral
    (MeasureTheory.Measure.restrict (omegaMeasure p q) S)
    (fun u => omegaIntegrand p q n X Y u)

noncomputable def VnDeltaSq (p q n : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → EuclideanSpace ℝ (Fin q))
    (δ : ℝ) : ℝ :=
  restrictedIntegral p q n X Y
    {u | δ ≤ ‖u.1‖ ∧ ‖u.1‖ ≤ 1 / δ ∧
      δ ≤ ‖u.2‖ ∧ ‖u.2‖ ≤ 1 / δ}

def claim_1 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
  ∀ (X : Fin n → EuclideanSpace ℝ (Fin p))
    (Y : Fin n → EuclideanSpace ℝ (Fin q))
    (δ : ℝ), 0 < δ →
      |VnDeltaSq p q n X Y δ - Vn2 p q n X Y| ≤
        restrictedIntegral p q n X Y {u | ‖u.1‖ < δ} +
        restrictedIntegral p q n X Y {u | ‖u.1‖ > 1 / δ} +
        restrictedIntegral p q n X Y {u | ‖u.2‖ < δ} +
        restrictedIntegral p q n X Y {u | ‖u.2‖ > 1 / δ}

end Audit.A10234s48
