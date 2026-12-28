import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s40

open scoped BigOperators Classical

noncomputable def colMean {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  (∑ i : Fin n, X i j) / (n : ℝ)

noncomputable def colVar {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  (∑ i : Fin n, (X i j - colMean X j) ^ 2) / (n : ℝ)

def standardizedColumns {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ j : Fin p, colMean X j = 0 ∧ colVar X j = 1

noncomputable def componentScore {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (j : Fin p) : ℝ :=
  ∑ i : Fin n, X i j * y i

noncomputable def floorPart (γ : ℝ) (n : ℕ) : ℕ :=
  Int.toNat (Int.floor (γ * (n : ℝ)))

def IsTopD {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (M : Finset (Fin p)) (d : ℕ) : Prop :=
  M.card = d ∧
    ∀ j : Fin p, j ∉ M → ∀ i : Fin p, i ∈ M →
      |componentScore X y j| ≤ |componentScore X y i|

def IsMgamma {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (γ : ℝ) (M : Finset (Fin p)) : Prop :=
  M.card = floorPart γ n ∧ IsTopD X y M (floorPart γ n)

noncomputable def trueModel {p : ℕ} (β : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun j : Fin p => β j ≠ 0)

noncomputable def extractColumns {n p d : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (e : Fin d → Fin p) : Matrix (Fin n) (Fin d) ℝ :=
  fun r k => X r (e k)

noncomputable def retainedVector {p d : ℕ} (β : Fin p → ℝ)
    (e : Fin d → Fin p) : Fin d → ℝ :=
  fun k => β (e k)

noncomputable def matVec {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (v : Fin d → ℝ) : Fin n → ℝ :=
  fun r => ∑ k : Fin d, A r k * v k

def fullLinearModel {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y ε : Fin n → ℝ) (β : Fin p → ℝ) : Prop :=
  ∀ r : Fin n, y r = (∑ j : Fin p, X r j * β j) + ε r

def IsEnum {p d : ℕ} (M : Finset (Fin p)) (e : Fin d → Fin p) : Prop :=
  Function.Injective e ∧
    ∀ j : Fin p, j ∈ M ↔ ∃ k : Fin d, e k = j

def claim_1 : Prop :=
  ∀ (p : ℕ → ℕ) (γ : ℕ → ℝ)
    (X : (n : ℕ) → Matrix (Fin n) (Fin (p n)) ℝ)
    (y : (n : ℕ) → Fin n → ℝ)
    (ε : (n : ℕ) → Fin n → ℝ)
    (β : (n : ℕ) → Fin (p n) → ℝ),
    (∀ n : ℕ, 0 < n → n < p n) →
    (∀ n : ℕ, 0 < n → 0 < γ n ∧ γ n < 1) →
    (∀ n : ℕ, 0 < n → standardizedColumns (X n)) →
    (∀ n : ℕ, 0 < n → fullLinearModel (X n) (y n) (ε n) (β n)) →
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (floorPart (γ n) n : ℝ))
      (fun n : ℕ => (n : ℝ)) →
    ∀ n : ℕ, 0 < n →
      ∀ M : Finset (Fin (p n)),
        IsMgamma (X n) (y n) (γ n) M →
        trueModel (β n) ⊆ M →
        ∃ e : Fin (floorPart (γ n) n) → Fin (p n),
          IsEnum M e ∧
          (∀ r : Fin n,
            y n r = matVec (extractColumns (X n) e) (retainedVector (β n) e) r + ε n r) ∧
          (trueModel (retainedVector (β n) e)).card = (trueModel (β n)).card

end Audit.A10236s40
