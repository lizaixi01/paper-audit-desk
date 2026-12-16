import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s12

noncomputable def oneSubR (r : ℕ) : ℝ := 1

noncomputable def logLamCoeff (lam : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else (∏ i ∈ Finset.range (m - 1), (lam - 1 - (i : ℝ))) / (Nat.factorial m : ℝ)

noncomputable def logLamPS (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (logLamCoeff lam)

noncomputable def logLamOverTPS (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => logLamCoeff lam (n + 1))

noncomputable def fallingPoly (n : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (i : ℝ))

noncomputable def S1 (n l : ℕ) : ℝ :=
  (fallingPoly n).coeff l

noncomputable def Ddeg (lam : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * PowerSeries.coeff n (logLamOverTPS lam)

noncomputable def Dorder (r : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * PowerSeries.coeff n ((logLamOverTPS lam) ^ r)

noncomputable def multinomialCoeff (r N : ℕ) (l : Fin r → ℕ) : ℝ :=
  (Nat.factorial N : ℝ) / ∏ i : Fin r, (Nat.factorial (l i) : ℝ)

noncomputable def tuplesSumEq (r m : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.range (m + 1))).filter (fun l => ∑ i, l i = m)

noncomputable def denomPrinted (r : ℕ) (l : Fin r → ℕ) : ℝ :=
  ∏ i : Fin r, (if i.val + 1 = r then (oneSubR r + 1) else ((l i : ℝ) + 1))

noncomputable def claim_1 : Prop :=
  ∀ (n m r : ℕ) (lam : ℝ),
    Dorder r lam n =
      (∑ l ∈ tuplesSumEq r m,
        multinomialCoeff r n l * ∏ i : Fin r, Ddeg lam (l i)) ∧
    Dorder r lam n =
      ∑ m' ∈ Finset.range (n + 1),
        lam ^ m' *
          (∑ l ∈ tuplesSumEq r m',
            multinomialCoeff r m' l *
              (S1 (n + r) (m' + r) / denomPrinted r l) *
              ((Nat.choose (m' + r) r : ℝ) / (Nat.choose (n + r) r : ℝ)))

end Audit.A2532s12
