import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s14

noncomputable def larsS {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - ∑ j, X i j * β j) ^ 2

noncomputable def larsT {m : ℕ} (β : Fin m → ℝ) : ℝ := ∑ j, |β j|

noncomputable def larsC {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, X i j * (y i - ∑ k, X i k * β k)

noncomputable def larsChat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : ℝ :=
  ⨆ j, |larsC X y β j|

def larsIsLasso {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (t : ℝ)
    (β : Fin m → ℝ) : Prop :=
  larsT β ≤ t ∧ ∀ β' : Fin m → ℝ, larsT β' ≤ t → larsS X y β ≤ larsS X y β'

noncomputable def larsA1 {m : ℕ} (β : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => β j ≠ 0)

noncomputable def larsA0 {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => β j = 0 ∧ |larsC X y β j| = larsChat X y β)

noncomputable def larsA10 {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : Finset (Fin m) :=
  larsA1 β ∪ larsA0 X y β

noncomputable def larsA2 {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β : Fin m → ℝ) : Finset (Fin m) :=
  (larsA10 X y β)ᶜ

noncomputable def larsSpath {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β d : Fin m → ℝ) (γ : ℝ) : ℝ :=
  larsS X y (fun j => β j + γ * d j)

noncomputable def larsTpath {m : ℕ} (β d : Fin m → ℝ) (γ : ℝ) : ℝ :=
  larsT (fun j => β j + γ * d j)

noncomputable def larsSdot {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β d : Fin m → ℝ) : ℝ :=
  deriv (larsSpath X y β d) 0

noncomputable def larsTdot {m : ℕ} (β d : Fin m → ℝ) : ℝ :=
  deriv (larsTpath β d) 0

noncomputable def larsR {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β d : Fin m → ℝ) : ℝ :=
  -larsSdot X y β d / larsTdot β d

noncomputable def larsdplus {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β d : Fin m → ℝ) : ℝ :=
  ∑ j ∈ larsA10 X y β, d j

noncomputable def larsL {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (β d : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i, ((∑ j, X i j * d j) / larsdplus X y β d) ^ 2)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ),
    (∑ i, y i) = 0 →
    (∀ j : Fin m, (∑ i, X i j) = 0) →
    (∀ j : Fin m, (∑ i, (X i j) ^ 2) = 1) →
    LinearIndependent ℝ (fun j : Fin m => fun i : Fin n => X i j) →
    ∀ (t0 : ℝ) (β : Fin m → ℝ),
      0 ≤ t0 →
      larsIsLasso X y t0 β →
      (∃ t1 : ℝ, t0 < t1 ∧ ∃ A : Finset (Fin m),
        ∀ t : ℝ, t0 < t → t < t1 →
          ∃ βt : Fin m → ℝ, larsIsLasso X y t βt ∧ larsA1 βt = A) →
      ∀ d : Fin m → ℝ,
        larsTdot β d ≠ 0 →
        larsR X y β d ≤ 2 * larsChat X y β ∧
        (larsR X y β d = 2 * larsChat X y β →
          (∀ j ∈ larsA2 X y β, d j = 0) ∧
          (∀ γ : ℝ, 0 < γ →
            larsTpath β d γ - larsTpath β d 0 = γ * larsTdot β d →
            larsSpath X y β d γ - larsSpath X y β d 0
              = -2 * larsChat X y β * (larsTpath β d γ - larsTpath β d 0)
                + (larsL X y β d) ^ 2 * (larsTpath β d γ - larsTpath β d 0) ^ 2))

end Audit.A3271s14
