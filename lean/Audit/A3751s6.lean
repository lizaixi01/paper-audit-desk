import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3751s6

noncomputable def stateProb (S : Type) [Fintype S] (d0 : S → ℝ) (P : S → S → ℝ) :
    ℕ → S → ℝ
  | 0 => d0
  | (n + 1) => fun s' => ∑ s : S, stateProb S d0 P n s * P s s'

noncomputable def policyKernel (S A : Type) [Fintype A] (T : S → A → S → ℝ)
    (pi : S → A → ℝ) : S → S → ℝ :=
  fun s s' => ∑ a : A, pi s a * T s a s'

noncomputable def discStateDist (S A : Type) [Fintype S] [Fintype A] (gamma : ℝ)
    (d0 : S → ℝ) (T : S → A → S → ℝ) (pi : S → A → ℝ) (s : S) : ℝ :=
  (1 - gamma) * ∑' n : ℕ, gamma ^ n * stateProb S d0 (policyKernel S A T pi) n s

noncomputable def expectedReturn (S A : Type) [Fintype S] [Fintype A] (gamma : ℝ)
    (d0 : S → ℝ) (T : S → A → S → ℝ) (r : S → A → ℝ) (pi : S → A → ℝ) : ℝ :=
  ∑' n : ℕ, gamma ^ n *
    ∑ s : S, stateProb S d0 (policyKernel S A T pi) n s * ∑ a : A, pi s a * r s a

noncomputable def cntSA (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Finset (S × A × ℝ × S)) (s : S) (a : A) : ℕ :=
  (D.filter (fun t => t.1 = s ∧ t.2.1 = a)).card

noncomputable def cntS (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Finset (S × A × ℝ × S)) (s : S) : ℕ :=
  (D.filter (fun t => t.1 = s)).card

noncomputable def empReward (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Finset (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (∑ t ∈ D.filter (fun t => t.1 = s ∧ t.2.1 = a), t.2.2.1) / (cntSA S A D s a : ℝ)

noncomputable def empTrans (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Finset (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  ((D.filter (fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s')).card : ℝ) /
    (cntSA S A D s a : ℝ)

noncomputable def empBehavior (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Finset (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (cntSA S A D s a : ℝ) / (cntS S A D s : ℝ)

noncomputable def DCQL (S A : Type) [Fintype A] (pi pib : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, pi s a * (pi s a / pib s a - 1)

noncomputable def cqlObjective (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] (gamma alpha : ℝ) (d0 : S → ℝ) (D : Finset (S × A × ℝ × S))
    (pi : S → A → ℝ) : ℝ :=
  expectedReturn S A gamma d0 (empTrans S A D) (empReward S A D) pi -
    alpha / (1 - gamma) *
      ∑ s : S, discStateDist S A gamma d0 (empTrans S A D) pi s *
        DCQL S A pi (empBehavior S A D) s

noncomputable def zetaVal (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (gamma Rmax Cr CT : ℝ) (d0 : S → ℝ)
    (D : Finset (S × A × ℝ × S)) (pistar : S → A → ℝ) : ℝ :=
  2 * (Cr / (1 - gamma) + gamma * Rmax * CT / (1 - gamma) ^ 2) *
      (∑ s : S, discStateDist S A gamma d0 (empTrans S A D) pistar s *
        (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (cntS S A D s : ℝ) *
          Real.sqrt (DCQL S A pistar (empBehavior S A D) s + 1))) -
    (expectedReturn S A gamma d0 (empTrans S A D) (empReward S A D) pistar -
      expectedReturn S A gamma d0 (empTrans S A D) (empReward S A D) (empBehavior S A D))

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (Omega : Type) [MeasurableSpace Omega] (mu : MeasureTheory.Measure Omega)
    (D : Omega → Finset (S × A × ℝ × S))
    (gamma Rmax delta Cr CT alpha : ℝ) (d0 : S → ℝ) (T : S → A → S → ℝ) (r : S → A → ℝ)
    (pistar : Omega → S → A → ℝ),
    mu Set.univ = 1 →
    0 < gamma → gamma < 1 →
    0 < delta → delta < 1 →
    0 < alpha →
    (∀ s : S, 0 ≤ d0 s) →
    (∑ s : S, d0 s) = 1 →
    (∀ s : S, ∀ a : A, |r s a| ≤ Rmax) →
    (∀ s : S, ∀ a : A, ∀ s' : S, 0 ≤ T s a s') →
    (∀ s : S, ∀ a : A, (∑ s' : S, T s a s') = 1) →
    (∀ w : Omega, ∀ s : S, (∃ t ∈ D w, t.1 = s) → 0 < cntS S A (D w) s) →
    (∀ w : Omega, ∀ s : S, (∃ t ∈ D w, t.1 = s) →
      ∀ a : A, 0 < empBehavior S A (D w) s a) →
    (∀ w : Omega, ∀ s : S, ∀ a : A, 0 ≤ pistar w s a) →
    (∀ w : Omega, ∀ s : S, (∑ a : A, pistar w s a) = 1) →
    (∀ w : Omega, ∀ pi : S → A → ℝ,
      (∀ s : S, ∀ a : A, 0 ≤ pi s a) →
      (∀ s : S, (∑ a : A, pi s a) = 1) →
      cqlObjective S A gamma alpha d0 (D w) pi ≤
        cqlObjective S A gamma alpha d0 (D w) (pistar w)) →
    MeasureTheory.Measure.toOuterMeasure mu
        {w : Omega |
          (∀ s : S, ∀ a : A, (∃ t ∈ D w, t.1 = s ∧ t.2.1 = a) →
            |empReward S A (D w) s a - r s a| ≤
              Cr / Real.sqrt (cntSA S A (D w) s a : ℝ)) ∧
          (∀ s : S, ∀ a : A, (∃ t ∈ D w, t.1 = s ∧ t.2.1 = a) →
            (∑ s' : S, |empTrans S A (D w) s a s' - T s a s'|) ≤
              CT / Real.sqrt (cntSA S A (D w) s a : ℝ))}
      ≥ ENNReal.ofReal (1 - delta) →
    MeasureTheory.Measure.toOuterMeasure mu
        {w : Omega |
          expectedReturn S A gamma d0 T r (pistar w) ≥
            expectedReturn S A gamma d0 T r (empBehavior S A (D w)) -
              zetaVal S A gamma Rmax Cr CT d0 (D w) (pistar w)}
      ≥ ENNReal.ofReal (1 - delta)

end Audit.A3751s6
