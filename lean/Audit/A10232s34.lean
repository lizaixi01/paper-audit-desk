import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s34

noncomputable def l1 {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun i => |v i|)

noncomputable def l2sq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun i => (v i) ^ 2)

noncomputable def linfty {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin m => |v i|))

noncomputable def restrictOn {m : ℕ} (T : Finset (Fin m)) (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i ∈ T then v i else 0

noncomputable def restrictOff {m : ℕ} (T : Finset (Fin m)) (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i ∈ T then 0 else v i

noncomputable def mulX {n p : ℕ} (X : Fin n → Fin p → ℝ) (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => Finset.sum Finset.univ (fun j => X i j * v j)

noncomputable def transposeMulX {n p : ℕ} (X : Fin n → Fin p → ℝ) (u : Fin n → ℝ) : Fin p → ℝ :=
  fun j => Finset.sum Finset.univ (fun i => X i j * u i)

noncomputable def xTransposeX {n p : ℕ} (X : Fin n → Fin p → ℝ) (v : Fin p → ℝ) : Fin p → ℝ :=
  transposeMulX X (mulX X v)

noncomputable def dotProduct {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun i => u i * v i)

noncomputable def unitColumns {n p : ℕ} (X : Fin n → Fin p → ℝ) : Prop :=
  ∀ j : Fin p, l2sq (fun i : Fin n => X i j) = 1

noncomputable def HasRestrictedIsometry {n p : ℕ} (X : Fin n → Fin p → ℝ) (r : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧
  ∀ T : Finset (Fin p),
    T.card ≤ r →
    ∀ c : Fin p → ℝ,
      (∀ j : Fin p, j ∉ T → c j = 0) →
      (1 - d) * l2sq c ≤ l2sq (mulX X c) ∧
      l2sq (mulX X c) ≤ (1 + d) * l2sq c

noncomputable def restrictedIsometryConstant {n p : ℕ} (X : Fin n → Fin p → ℝ) (r : ℕ) : ℝ :=
  sInf {d : ℝ | HasRestrictedIsometry X r d}

noncomputable def HasRestrictedOrthogonality {n p : ℕ} (X : Fin n → Fin p → ℝ) (r s : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧
  ∀ T T' : Finset (Fin p),
    (∀ i : Fin p, i ∈ T → i ∈ T' → False) →
    T.card ≤ r →
    T'.card ≤ s →
    ∀ c c' : Fin p → ℝ,
      (∀ j : Fin p, j ∉ T → c j = 0) →
      (∀ j : Fin p, j ∉ T' → c' j = 0) →
      |dotProduct (mulX X c) (mulX X c')| ≤
        t * Real.sqrt (l2sq c) * Real.sqrt (l2sq c')

noncomputable def restrictedOrthogonalityConstant {n p : ℕ} (X : Fin n → Fin p → ℝ) (r s : ℕ) : ℝ :=
  sInf {t : ℝ | HasRestrictedOrthogonality X r s t}

noncomputable def constrainedSup {n p : ℕ} (X : Fin n → Fin p → ℝ) (T0 : Finset (Fin p)) (lam : ℝ) : ℝ :=
  sSup {y : ℝ |
    ∃ h : Fin p → ℝ,
      l1 (restrictOff T0 h) ≤ l1 (restrictOn T0 h) ∧
      linfty (xTransposeX X h) ≤ 2 * lam ∧
      y = l2sq h}

def claim_1 : Prop :=
  ∀ (n p S : ℕ)
    (X : Fin n → Fin p → ℝ)
    (β : Fin p → ℝ)
    (T0 : Finset (Fin p)),
    0 < p →
    3 * S ≤ p →
    unitColumns X →
    (∀ i : Fin p, i ∈ T0 ↔ β i ≠ 0) →
    T0.card ≤ S →
    restrictedIsometryConstant X (2 * S) +
      restrictedOrthogonalityConstant X S (2 * S) < 1 →
    ∃ C : ℝ,
      0 < C ∧
      ∀ lam : ℝ,
        0 < lam →
        constrainedSup X T0 lam ≤ C * lam ^ 2 * (T0.card : ℝ)

end Audit.A10232s34
