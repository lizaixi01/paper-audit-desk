import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s8

noncomputable def l1Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, |v i|

noncomputable def l2Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin p, (v i) ^ 2)

noncomputable def lInfNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin p => |v i|))

noncomputable def restrictedIsometryConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf { d : ℝ | ∀ (T : Finset (Fin p)), T.card ≤ S → ∀ (c : Fin p → ℝ),
    (1 - d) * (∑ j ∈ T, (c j) ^ 2) ≤ ∑ k : Fin n, (∑ j ∈ T, X k j * c j) ^ 2 ∧
    ∑ k : Fin n, (∑ j ∈ T, X k j * c j) ^ 2 ≤ (1 + d) * (∑ j ∈ T, (c j) ^ 2) }

noncomputable def restrictedOrthogonalityConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S S' : ℕ) : ℝ :=
  sInf { d : ℝ | ∀ (T T' : Finset (Fin p)), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ (c c' : Fin p → ℝ),
      |∑ k : Fin n, (∑ j ∈ T, X k j * c j) * (∑ j' ∈ T', X k j' * c' j')| ≤
        d * Real.sqrt (∑ j ∈ T, (c j) ^ 2) * Real.sqrt (∑ j' ∈ T', (c' j') ^ 2) }

def isSparse {p : ℕ} (S : ℕ) (v : Fin p → ℝ) : Prop :=
  ∃ T : Finset (Fin p), T.card ≤ S ∧ ∀ i : Fin p, i ∉ T → v i = 0

def claim_1 : Prop :=
  ∀ (n p S : ℕ), 0 < n → 0 < p → 0 < S → S + 2 * S ≤ p →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ),
    (∀ j : Fin p, l2Norm (fun i : Fin n => X i j) = 1) →
    let delta := restrictedIsometryConstant X (2 * S);
    let theta := restrictedOrthogonalityConstant X S (2 * S);
    delta + theta < 1 →
    ∀ (β : Fin p → ℝ) (lam : ℝ),
      isSparse S β →
      0 < lam →
      l2Norm β < lam * Real.sqrt (S : ℝ) →
      ∃ (β' β'' : Fin p → ℝ),
        β = β' + β'' ∧
        l2Norm β' ≤ ((1 + delta) / (1 - delta - theta)) * l2Norm β ∧
        l1Norm β' ≤ ((1 + delta) / (1 - delta - theta)) * ((l2Norm β) ^ 2 / lam) ∧
        lInfNorm (Matrix.mulVec (Matrix.transpose X) (Matrix.mulVec X β'')) <
          ((1 - delta ^ 2) / (1 - delta - theta)) * lam

end Audit.A10232s8
