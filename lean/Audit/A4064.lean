import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4064

open BigOperators
open scoped Matrix

noncomputable def lqrF {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (K : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := A - B * K

noncomputable def lqrP {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (K : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' t : ℕ, ((lqrF A B K)ᵀ ^ t) * (Q + Kᵀ * R * K) * (lqrF A B K ^ t)

noncomputable def lqrSig {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' t : ℕ, (lqrF A B K ^ t) * S0 * ((lqrF A B K)ᵀ ^ t)

noncomputable def lqrC {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  Matrix.trace (lqrP A B Q R K * S0)

noncomputable def lqrE {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (K : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  (R + Bᵀ * lqrP A B Q R K * B) * K - Bᵀ * lqrP A B Q R K * A

noncomputable def lqrGrad {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin k) (Fin d) ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  ((2 : ℝ) • lqrE A B Q R K) * lqrSig A B S0 K

def lqrStable {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin k) (Fin d) ℝ) : Prop :=
  (Summable fun t : ℕ => ((lqrF A B K)ᵀ ^ t) * (Q + Kᵀ * R * K) * (lqrF A B K ^ t)) ∧
  Summable fun t : ℕ => (lqrF A B K ^ t) * S0 * ((lqrF A B K)ᵀ ^ t)

def lqrOpt {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (Kstar : Matrix (Fin k) (Fin d) ℝ) : Prop :=
  lqrStable A B Q R S0 Kstar ∧
  ∀ K : Matrix (Fin k) (Fin d) ℝ, lqrStable A B Q R S0 K →
    lqrC A B Q R S0 Kstar ≤ lqrC A B Q R S0 K

noncomputable def smin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (sInf {q : ℝ | ∃ v : Fin n → ℝ, (∑ i, v i ^ 2) = 1 ∧
    q = dotProduct v ((Mᵀ * M).mulVec v)})

def lqrSeq {α : Type} (U : α → α) (K0 : α) : ℕ → α
  | 0 => K0
  | n + 1 => U (lqrSeq U K0 n)

noncomputable def lqrUGN {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (K : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  K - (R + Bᵀ * lqrP A B Q R K * B)⁻¹ * lqrGrad A B Q R S0 K * (lqrSig A B S0 K)⁻¹

open scoped Matrix.Norms.L2Operator in
noncomputable def lqrEtaNPG {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (K0 : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  1 / (‖R‖ + ‖B‖ ^ 2 * lqrC A B Q R S0 K0 / smin S0)

noncomputable def lqrUNPG {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ) (eta : ℝ) (K : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin k) (Fin d) ℝ :=
  K - (eta • lqrGrad A B Q R S0 K) * (lqrSig A B S0 K)⁻¹

open scoped Matrix.Norms.L2Operator in
def claim_1 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ), Q.PosDef → R.PosDef → S0.PosSemidef →
    ∀ (K K' : Matrix (Fin k) (Fin d) ℝ), lqrStable A B Q R S0 K → lqrStable A B Q R S0 K' →
      Matrix.trace (lqrP A B Q R K' * S0) - Matrix.trace (lqrP A B Q R K * S0)
        = -2 * Matrix.trace (lqrSig A B S0 K' * (K - K')ᵀ * lqrE A B Q R K)
          + Matrix.trace (lqrSig A B S0 K' * (K - K')ᵀ *
            (R + Bᵀ * lqrP A B Q R K * B) * (K - K'))

open scoped Matrix.Norms.L2Operator in
def claim_2 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ), Q.PosDef → R.PosDef → S0.PosSemidef →
    ∀ (K K' Kstar : Matrix (Fin k) (Fin d) ℝ) (eta : ℝ),
      lqrOpt A B Q R S0 Kstar → lqrStable A B Q R S0 K →
      0 < smin (lqrSig A B S0 K) → eta ≤ 1 →
      K' = K - eta • ((R + Bᵀ * lqrP A B Q R K * B)⁻¹ * lqrGrad A B Q R S0 K *
        (lqrSig A B S0 K)⁻¹) →
      lqrC A B Q R S0 K' - lqrC A B Q R S0 Kstar ≤
        (1 - eta * smin S0 / ‖lqrSig A B S0 Kstar‖) *
          (lqrC A B Q R S0 K - lqrC A B Q R S0 Kstar)

open scoped Matrix.Norms.L2Operator in
def claim_3 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ), Q.PosDef → R.PosDef → S0.PosSemidef →
    ∀ (K Kstar : Matrix (Fin k) (Fin d) ℝ),
      lqrOpt A B Q R S0 Kstar → lqrStable A B Q R S0 K →
      0 < smin (lqrSig A B S0 K) →
      lqrC A B Q R S0 K - lqrC A B Q R S0 Kstar ≤
        (‖lqrSig A B S0 Kstar‖ / (smin (lqrSig A B S0 K) ^ 2 * smin R)) *
          Matrix.trace ((lqrGrad A B Q R S0 K)ᵀ * lqrGrad A B Q R S0 K)

def claim_4 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ), Q.PosDef → R.PosDef → S0.PosSemidef →
    ∀ (Kstar K : Matrix (Fin k) (Fin d) ℝ),
      lqrOpt A B Q R S0 Kstar → lqrStable A B Q R S0 K →
      lqrGrad A B Q R S0 K = 0 →
      lqrOpt A B Q R S0 K ∨ Matrix.rank (lqrSig A B S0 K) < d

open scoped Matrix.Norms.L2Operator in
def claim_5 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ), Q.PosDef → R.PosDef → S0.PosSemidef → 0 < smin S0 →
    ∀ (K Kstar : Matrix (Fin k) (Fin d) ℝ),
      lqrOpt A B Q R S0 Kstar → lqrStable A B Q R S0 K →
      lqrC A B Q R S0 K - lqrC A B Q R S0 Kstar ≤
        (‖lqrSig A B S0 Kstar‖ / (smin S0 ^ 2 * smin R)) *
          Matrix.trace ((lqrGrad A B Q R S0 K)ᵀ * lqrGrad A B Q R S0 K)

open scoped Matrix.Norms.L2Operator in
def claim_6 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ), Q.PosDef → R.PosDef → S0.PosSemidef →
    ∀ (K0 Kstar : Matrix (Fin k) (Fin d) ℝ),
      lqrOpt A B Q R S0 Kstar → lqrStable A B Q R S0 K0 → 0 < smin S0 →
      ∀ eps : ℝ, 0 < eps →
        ((∀ N : ℕ, ((N : ℝ) ≥ ‖lqrSig A B S0 Kstar‖ / smin S0 *
              Real.log ((lqrC A B Q R S0 K0 - lqrC A B Q R S0 Kstar) / eps)) →
            lqrC A B Q R S0 (lqrSeq (lqrUGN A B Q R S0) K0 N) -
              lqrC A B Q R S0 Kstar ≤ eps) ∧
         (∀ N : ℕ, ((N : ℝ) ≥ ‖lqrSig A B S0 Kstar‖ / smin S0 *
              (‖R‖ / smin R + ‖B‖ ^ 2 * lqrC A B Q R S0 K0 / (smin S0 * smin R)) *
              Real.log ((lqrC A B Q R S0 K0 - lqrC A B Q R S0 Kstar) / eps)) →
            lqrC A B Q R S0
              (lqrSeq (lqrUNPG A B Q R S0 (lqrEtaNPG A B Q R S0 K0)) K0 N) -
              lqrC A B Q R S0 Kstar ≤ eps))

open scoped Matrix.Norms.Frobenius in
def claim_7 : Prop :=
  ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    (S0 : Matrix (Fin d) (Fin d) ℝ), Q.PosDef → R.PosDef → S0.PosSemidef →
    ∀ K : Matrix (Fin k) (Fin d) ℝ, lqrStable A B Q R S0 K →
      (fun DK : Matrix (Fin k) (Fin d) ℝ =>
          lqrC A B Q R S0 (K + DK) - lqrC A B Q R S0 K -
            2 * Matrix.trace (lqrE A B Q R K * lqrSig A B S0 K * DKᵀ))
        =o[nhds 0] fun DK : Matrix (Fin k) (Fin d) ℝ => ‖DK‖

end Audit.A4064
