import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s53

def claimDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

noncomputable def claimSign (x : ℝ) : ℝ :=
  if 0 < x then (1 : ℝ) else if x < 0 then (-1 : ℝ) else (0 : ℝ)

def claimOuter {n : ℕ} (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x i * y j

def claimOrthonormal {n r : ℕ} (f : Fin r → Fin n → ℝ) : Prop :=
  ∀ i j : Fin r,
    claimDot (f i) (f j) = if i = j then (1 : ℝ) else (0 : ℝ)

def claimIsSVD {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (sigma : Fin r → ℝ) (lvec rvec : Fin r → Fin n → ℝ) : Prop :=
  (∀ k : Fin r, 0 < sigma k) ∧
  claimOrthonormal lvec ∧
  claimOrthonormal rvec ∧
  M = ∑ k : Fin r, sigma k • claimOuter (lvec k) (rvec k)

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r → r ≤ n →
  ∀ (M : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin r → ℝ)
    (u v : Fin r → Fin n → ℝ),
    (∀ k : Fin r, lam k ≠ 0) →
    claimOrthonormal u →
    claimOrthonormal v →
    M = ∑ k : Fin r, lam k • claimOuter (u k) (v k) →
    claimIsSVD M (fun k : Fin r => |lam k|)
      (fun k : Fin r => claimSign (lam k) • u k) v

end Audit.A10219s53
