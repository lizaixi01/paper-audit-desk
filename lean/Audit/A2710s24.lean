import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s24

noncomputable def vecInfNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ i : Fin n, r = |x i|}

noncomputable def transportEntry {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  Real.exp ((u i + v j - C i j) / η)

noncomputable def rowSum {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, transportEntry η C u v i j

noncomputable def colSum {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, transportEntry η C u v i j

noncomputable def updateU {n : ℕ} (η τ : ℝ) (A : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun i : Fin n =>
    (u i / η + Real.log (A i) - Real.log (rowSum η C u v i)) *
      (η * τ / (η + τ))

noncomputable def updateV {n : ℕ} (η τ : ℝ) (B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun j : Fin n =>
    (v j / η + Real.log (B j) - Real.log (colSum η C u v j)) *
      (η * τ / (η + τ))

noncomputable def sinkhornState {n : ℕ} (η τ : ℝ) (A B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (k : ℕ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  Nat.rec
    (motive := fun _ : ℕ => (Fin n → ℝ) × (Fin n → ℝ))
    ((fun _ : Fin n => (0 : ℝ)), (fun _ : Fin n => (0 : ℝ)))
    (fun j p =>
      if j % 2 = 0 then
        (updateU η τ A C p.1 p.2, p.2)
      else
        (p.1, updateV η τ B C p.1 p.2))
    k

noncomputable def sinkhornU {n : ℕ} (η τ : ℝ) (A B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (sinkhornState η τ A B C k).1

noncomputable def sinkhornV {n : ℕ} (η τ : ℝ) (A B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (sinkhornState η τ A B C k).2

noncomputable def dualObjective {n : ℕ} (η τ : ℝ) (A B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, ∑ j : Fin n,
      Real.exp ((u i + v j - C i j) / η))
    + τ * (∑ i : Fin n, Real.exp ((-(u i)) / τ) * A i)
    + τ * (∑ j : Fin n, Real.exp ((-(v j)) / τ) * B j)

def IsDualMinimizer {n : ℕ} (η τ : ℝ) (A B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (uStar vStar : Fin n → ℝ) : Prop :=
  ∀ u v : Fin n → ℝ,
    dualObjective η τ A B C uStar vStar ≤ dualObjective η τ A B C u v

def PositiveVector {n : ℕ} (A : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < A i

def Regularity {n : ℕ} (η τ : ℝ) (A B : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) : Prop :=
  0 < (∑ i : Fin n, A i) ∧
  0 < (∑ j : Fin n, B j) ∧
  0 < η ∧ 0 < τ ∧
  ∀ i : Fin n, ∀ j : Fin n, 0 ≤ C i j

noncomputable def eta0 : ℝ := (1 : ℝ) / 2

noncomputable def tau0 : ℝ := (5 : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (uStar vStar : Fin n → ℝ),
    PositiveVector A →
    PositiveVector B →
    Regularity eta0 tau0 A B C →
    IsDualMinimizer eta0 tau0 A B C uStar vStar →
    ∀ k : ℕ,
      k ≤ 100 →
      Even k →
      (0 < vecInfNorm (fun i : Fin n =>
          sinkhornU eta0 tau0 A B C (k + 1) i - uStar i) →
        (tau0 + eta0) / tau0 ≤
          vecInfNorm (fun i : Fin n =>
            sinkhornV eta0 tau0 A B C k i - vStar i) /
          vecInfNorm (fun i : Fin n =>
            sinkhornU eta0 tau0 A B C (k + 1) i - uStar i)) ∧
      (0 < k →
        0 < vecInfNorm (fun i : Fin n =>
          sinkhornV eta0 tau0 A B C k i - vStar i) →
        (tau0 + eta0) / tau0 ≤
          vecInfNorm (fun i : Fin n =>
            sinkhornU eta0 tau0 A B C (k - 1) i - uStar i) /
          vecInfNorm (fun i : Fin n =>
            sinkhornV eta0 tau0 A B C k i - vStar i))

end Audit.A2710s24
