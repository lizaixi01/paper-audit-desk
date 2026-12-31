import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s16

noncomputable def supportCard {p : ℕ} (v : Fin p → ℝ) : ℕ :=
  Set.ncard {j : Fin p | v j ≠ 0}

noncomputable def ell2Sq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).sum (fun i => v i * v i)

noncomputable def realInner {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).sum (fun i => u i * v i)

noncomputable def columnNorm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : ℝ :=
  Real.sqrt (ell2Sq (fun i : Fin n => X i j))

noncomputable def delta {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {d : ℝ |
    0 ≤ d ∧
      ∀ c : Fin p → ℝ,
        supportCard c ≤ S →
          (1 - d) * ell2Sq c ≤ ell2Sq (X.mulVec c) ∧
            ell2Sq (X.mulVec c) ≤ (1 + d) * ell2Sq c}

noncomputable def theta {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S T : ℕ) : ℝ :=
  sInf {t : ℝ |
    0 ≤ t ∧
      ∀ c d : Fin p → ℝ,
        supportCard c ≤ S →
          supportCard d ≤ T →
            (∀ j : Fin p, c j * d j = 0) →
              |realInner (X.mulVec c) (X.mulVec d)| ≤
                t * (Real.sqrt (ell2Sq c) * Real.sqrt (ell2Sq d))}

def claim_1 : Prop :=
  ∀ (n p S : ℕ) (X : Matrix (Fin n) (Fin p) ℝ),
    0 < n →
    n < p →
    3 * S ≤ p →
    (∀ j : Fin p, columnNorm X j = 1) →
    ((2 * S > n) → delta X (2 * S) ≥ 1) ∧
    ((delta X (2 * S) + theta X S (2 * S) < 1) → 2 * S < n)

end Audit.A10232s16
