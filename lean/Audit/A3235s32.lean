import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3235s32

open scoped BigOperators

noncomputable def rows {m n : ℕ} (A : Fin m → Fin n → ℝ) (i : Fin m) : ℝ := ∑ j, A i j
noncomputable def cols {m n : ℕ} (A : Fin m → Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, A i j
noncomputable def gammaRatio {m n : ℕ} (A : Fin m → Fin n → ℝ) (t : ℝ) : ℝ :=
  ((∏ i, Real.Gamma (1+rows A i*t)) * (∏ j, Real.Gamma (1+cols A j*t))) /
    ((∏ i, ∏ j, Real.Gamma (1+A i j*t))^(2:ℝ))
noncomputable def mbeta {d : ℕ} (a : Fin d → ℝ) : ℝ := (∏ i, Real.Gamma (a i))/Real.Gamma (∑ i, a i)
noncomputable def multinomial {d : ℕ} (s : ℝ) (a : Fin d → ℝ) : ℝ :=
  Real.Gamma (1+s)/(∏ i, Real.Gamma (1+a i))
noncomputable def rb {m n : ℕ} (A : Fin m → Fin n → ℝ) (take : Fin m → Fin n) (t : ℝ) : ℝ :=
  ∏ i, mbeta (fun j => A i (take j)*t)
noncomputable def cb {m n : ℕ} (A : Fin m → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ j, mbeta (fun i => A i j*t)
def claim_1 : Prop := ∀ (m n l : ℕ) [NeZero m] [NeZero n] [NeZero l] (A : Fin m → Fin n → ℝ),
  (∀ i j, 0 < A i j) → ∀ theta y : Fin l → ℝ, ((∀ k, 0 < theta k ∧ theta k < 1) ∧ (∑ k, theta k = 1)) →
  (∀ k, 0 < y k) → ∀ take : Fin m → Fin n, (∀ j, (take j).val=j.val) →
  let z := ∑ k, theta k*y k
  let e := 2*m*n-m-n
  (rb A take z/(∏ k, (rb A take (y k))^(theta k))) * (cb A z/(∏ k, (cb A (y k))^(theta k))) ≥
    (∏ k, (y k)^((e:ℝ)*theta k))/(∑ k, (theta k*y k)^e) *
      ((∏ i, rows A i/(∏ j, A i j)) * (∏ j, cols A j/(∏ i,A i j)) *
      ∏ k, ((∏ i, (∏ j,A i j)/rows A i) * (∏ j,(∏ i,A i j)/cols A j))^(theta k))

end Audit.A3235s32
