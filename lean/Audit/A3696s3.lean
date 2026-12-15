import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s3

noncomputable def deltaS {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | ∀ T : Finset (Fin m), T.card ≤ S → ∀ c : Fin m → ℝ,
    (1 - δ) * (∑ j ∈ T, (c j) ^ 2) ≤
      (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ∧
    (∑ i : Fin p, (∑ j ∈ T, F i j * c j) ^ 2) ≤
      (1 + δ) * (∑ j ∈ T, (c j) ^ 2)}

noncomputable def thetaSSprime {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ : ℝ | ∀ T T' : Finset (Fin m), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ c c' : Fin m → ℝ,
      |(∑ i : Fin p, (∑ j ∈ T, F i j * c j) * (∑ j ∈ T', F i j * c' j))| ≤
        θ * Real.sqrt (∑ j ∈ T, (c j) ^ 2) * Real.sqrt (∑ j ∈ T', (c' j) ^ 2)}

noncomputable def thetaS {p m : ℕ} (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) : ℝ :=
  thetaSSprime F S S

def l1norm {m : ℕ} (d : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, |d j|

def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ),
    1 ≤ S → S ≤ m → S + S ≤ m → S + 2 * S ≤ m →
    deltaS F S + thetaS F S + thetaSSprime F S (2 * S) < 1 →
    ∀ (T : Finset (Fin m)) (c : Fin m → ℝ),
      T.card ≤ S → (∀ j : Fin m, j ∉ T → c j = 0) →
      ∀ d : Fin m → ℝ, F.mulVec d = F.mulVec c →
        l1norm c ≤ l1norm d ∧ (l1norm d ≤ l1norm c → d = c)

end Audit.A3696s3
