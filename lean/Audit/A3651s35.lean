import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s35

variable {n m : ℕ}

noncomputable def ip (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

noncomputable def sgncov (x : Fin m → (Fin n → ℝ)) (c : Fin m → ℝ) (j : Fin m) :
    Fin n → ℝ :=
  fun t => Real.sign (c j) * x j t

noncomputable def corr (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (prev : Fin n → ℝ) (j : Fin m) : ℝ :=
  ip (x j) (fun t => y t - prev t)

noncomputable def Chat (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (prev : Fin n → ℝ) : ℝ :=
  Finset.fold max 0 (fun j => |corr x y prev j|) Finset.univ

noncomputable def active (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (prev : Fin n → ℝ) : Finset (Fin m) :=
  Finset.filter (fun j => |corr x y prev j| = Chat x y prev) Finset.univ

noncomputable def gmat (x : Fin m → (Fin n → ℝ)) (c : Fin m → ℝ)
    (S : Finset (Fin m)) : Matrix {j // j ∈ S} {j // j ∈ S} ℝ :=
  Matrix.of fun i j => ip (sgncov x c i) (sgncov x c j)

noncomputable def ginv1 (x : Fin m → (Fin n → ℝ)) (c : Fin m → ℝ)
    (S : Finset (Fin m)) : {j // j ∈ S} → ℝ :=
  Matrix.mulVec (gmat x c S)⁻¹ (fun _ => (1 : ℝ))

noncomputable def avec (x : Fin m → (Fin n → ℝ)) (c : Fin m → ℝ)
    (S : Finset (Fin m)) : ℝ :=
  (∑ i, ginv1 x c S i) ^ (-(1 / 2 : ℝ))

noncomputable def wvec (x : Fin m → (Fin n → ℝ)) (c : Fin m → ℝ)
    (S : Finset (Fin m)) (i : {j // j ∈ S}) : ℝ :=
  avec x c S * ginv1 x c S i

noncomputable def uvec (x : Fin m → (Fin n → ℝ)) (c : Fin m → ℝ)
    (S : Finset (Fin m)) : Fin n → ℝ :=
  fun t => ∑ j : {j // j ∈ S}, wvec x c S j * sgncov x c j t

noncomputable def ain (x : Fin m → (Fin n → ℝ)) (c : Fin m → ℝ)
    (S : Finset (Fin m)) (j : Fin m) : ℝ :=
  ip (x j) (uvec x c S)

noncomputable def gammaHat (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (prev : Fin n → ℝ) : ℝ :=
  if active x y prev = Finset.univ then
    Chat x y prev / avec x (corr x y prev) (active x y prev)
  else
    sInf {t : ℝ | ∃ j : Fin m,
      j ∉ active x y prev ∧
      ((t = (Chat x y prev - corr x y prev j) /
            (avec x (corr x y prev) (active x y prev) -
              ain x (corr x y prev) (active x y prev) j) ∧ 0 < t) ∨
       (t = (Chat x y prev + corr x y prev j) /
            (avec x (corr x y prev) (active x y prev) +
              ain x (corr x y prev) (active x y prev) j) ∧ 0 < t))}

noncomputable def gammaBar (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (prev : Fin n → ℝ) : ℝ :=
  Chat x y prev / avec x (corr x y prev) (active x y prev)

noncomputable def projCoef (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (prev : Fin n → ℝ) : {j // j ∈ active x y prev} → ℝ :=
  Matrix.mulVec (gmat x (corr x y prev) (active x y prev))⁻¹
    (fun j => ip (sgncov x (corr x y prev) j) (fun t => y t - prev t))

noncomputable def ybar (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ)
    (prev : Fin n → ℝ) : Fin n → ℝ :=
  fun t => prev t +
    ∑ j : {j // j ∈ active x y prev},
      projCoef x y prev j * sgncov x (corr x y prev) j t

noncomputable def larsMu (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => fun _ => 0
  | (k + 1) =>
    fun t => larsMu x y k t +
      gammaHat x y (larsMu x y k) *
        uvec x (corr x y (larsMu x y k)) (active x y (larsMu x y k)) t

def larsSetup (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ) : Prop :=
  (∑ i, y i = 0) ∧
    (∀ j : Fin m, (∑ i, x j i = 0) ∧ ∑ i, (x j i) ^ 2 = 1) ∧
    LinearIndependent ℝ x

def claim_1 : Prop :=
  ∀ (n m : ℕ) (x : Fin m → (Fin n → ℝ)) (y : Fin n → ℝ),
    larsSetup x y →
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (larsMu x y k - larsMu x y (k - 1) =
        (gammaHat x y (larsMu x y (k - 1)) /
          gammaBar x y (larsMu x y (k - 1))) •
        (ybar x y (larsMu x y (k - 1)) - larsMu x y (k - 1))) ∧
      (k < m →
        gammaHat x y (larsMu x y (k - 1)) < gammaBar x y (larsMu x y (k - 1))) ∧
      (k = m →
        gammaHat x y (larsMu x y (m - 1)) = gammaBar x y (larsMu x y (m - 1)) ∧
        gammaHat x y (larsMu x y (m - 1)) =
          Chat x y (larsMu x y (m - 1)) /
            avec x (corr x y (larsMu x y (m - 1))) (active x y (larsMu x y (m - 1))) ∧
        larsMu x y m = ybar x y (larsMu x y (m - 1)))

end Audit.A3651s35
