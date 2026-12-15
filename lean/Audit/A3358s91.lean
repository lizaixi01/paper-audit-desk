import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s91

noncomputable def dotv {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i, u i * v i

noncomputable def enorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, u i ^ 2)

noncomputable def sgn (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

noncomputable def gram {n m : ℕ} (x : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : Matrix {j // j ∈ A} {j // j ∈ A} ℝ :=
  Matrix.of fun a b => dotv (s a.1 • x a.1) (s b.1 • x b.1)

noncomputable def Acoef {n m : ℕ} (x : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  (Real.sqrt (∑ a, ∑ b, (gram x s A)⁻¹ a b))⁻¹

noncomputable def wvec {n m : ℕ} (x : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : {j // j ∈ A} → ℝ :=
  fun a => Acoef x s A * ∑ b, (gram x s A)⁻¹ a b

noncomputable def uvec {n m : ℕ} (x : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : Fin n → ℝ :=
  ∑ a : {j // j ∈ A}, wvec x s A a • (s a.1 • x a.1)

noncomputable def ChatCurve {n m : ℕ} (x : Fin m → Fin n → ℝ) (y muHat u : Fin n → ℝ)
    (γ : ℝ) : ℝ :=
  ⨆ j, |dotv (x j) (y - muHat - γ • u)|

noncomputable def minAbsVal {n m : ℕ} (x : Fin m → Fin n → ℝ) (u : Fin n → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  sInf ((fun j => |dotv (x j) u|) '' (A : Set (Fin m)))

noncomputable def inCone {n m : ℕ} (x : Fin m → Fin n → ℝ) (s : Fin m → ℝ)
    (A : Finset (Fin m)) (v : Fin n → ℝ) : Prop :=
  ∃ P : Fin m → ℝ, (∀ j ∈ A, 0 ≤ P j) ∧ (∀ j ∉ A, P j = 0) ∧
    v = ∑ j, P j • (s j • x j)

noncomputable def claim_1 : Prop :=
  ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ) (y muHat : Fin n → ℝ)
    (Ahat Bhat : Finset (Fin m)),
    0 < n → 0 < m →
    LinearIndependent ℝ x →
    (∑ i, y i = 0) →
    (∀ j, ∑ i, x j i = 0) →
    (∀ j, ∑ i, x j i ^ 2 = 1) →
    (∃ C : ℝ, 0 < C ∧
      (∀ j, |dotv (x j) (y - muHat)| ≤ C) ∧
      (∀ j, j ∈ Ahat ↔ |dotv (x j) (y - muHat)| = C)) →
    Bhat ⊆ Ahat → Bhat.Nonempty →
    (∀ j ∈ Bhat,
      dotv ((fun k => sgn (dotv (x k) (y - muHat))) j • x j)
        (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) =
      Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) →
    (∀ j ∈ Ahat,
      Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat ≤
      dotv ((fun k => sgn (dotv (x k) (y - muHat))) j • x j)
        (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Bhat)) →
    (∃ P : Fin m → ℝ, (∀ j ∈ Ahat, 0 ≤ P j) ∧ (∀ j ∉ Ahat, P j = 0) ∧
      (∀ j, P j ≠ 0 ↔ j ∈ Bhat) ∧
      (∑ j, P j • ((fun k => sgn (dotv (x k) (y - muHat))) j • x j) =
        (Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Ahat /
          Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) •
        uvec x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) ∧
      (∀ v, inCone x (fun k => sgn (dotv (x k) (y - muHat))) Ahat v →
        (∑ i, (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Ahat i -
          ((Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Ahat /
            Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) •
          uvec x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) i) ^ 2) ≤
        (∑ i, (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Ahat i -
          v i) ^ 2))) →
    deriv (ChatCurve x y muHat
      (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Ahat)) 0 =
      - Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Ahat ∧
    deriv (ChatCurve x y muHat
      (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Bhat)) 0 =
      - Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat ∧
    deriv (ChatCurve x y muHat
        (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Ahat)) 0 =
      - minAbsVal x
        (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Ahat) Ahat ∧
    minAbsVal x
        (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) Ahat =
      Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat ∧
    (∀ u : Fin n → ℝ, enorm u = 1 →
      u ∈ Submodule.span ℝ
        {w | ∃ j ∈ Ahat,
          w = (fun k => sgn (dotv (x k) (y - muHat))) j • x j} →
      minAbsVal x u Ahat ≤
        Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat) ∧
    deriv (ChatCurve x y muHat
        (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Ahat)) 0 /
      deriv (ChatCurve x y muHat
        (uvec x (fun k => sgn (dotv (x k) (y - muHat))) Bhat)) 0 =
      Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Ahat /
        Acoef x (fun k => sgn (dotv (x k) (y - muHat))) Bhat

end Audit.A3358s91
