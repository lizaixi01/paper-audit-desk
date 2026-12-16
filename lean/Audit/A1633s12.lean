import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s12

def d1 (p n : ℕ) : ℕ := (p ^ n - 1) / 2 - 1

def d2 (p n : ℕ) : ℕ := p ^ n - 2

def quadChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℤ :=
  if x = 0 then 0
  else if ∃ y : K, y ≠ 0 ∧ y ^ 2 = x then 1
  else -1

def fu {p n : ℕ} {K : Type} [Field K] (u x : K) : K :=
  u * x ^ d1 p n + x ^ d2 p n

def deltaF {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => F (x + a) - F x = b)).card

def deltaU {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) : ℕ :=
  (Finset.univ.filter (fun ab : K × K => ab.1 ≠ 0)).sup
    (fun ab : K × K => deltaF F ab.1 ab.2)

def omegaI {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (F : K → K) (i : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun ab : K × K => ab.1 ≠ 0 ∧ deltaF F ab.1 ab.2 = i)).card

def GammaPN {K : Type} [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  ∑ x : K, quadChar (x * (x + 1) * (x + 4))

def claim_1 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Odd p →
    Odd n →
    p ^ n % 4 = 3 →
    p ^ n ≥ 7 →
    Fintype.card K = p ^ n →
    let q := p ^ n
    let F1 : K → K := fun x : K => fu (p := p) (n := n) (1 : K) x
    let Fm1 : K → K := fun x : K => fu (p := p) (n := n) (-1 : K) x
    let Γ : ℤ := GammaPN (K := K)
    deltaU F1 = deltaU Fm1 ∧
    (∀ i : ℕ, omegaI F1 i = omegaI Fm1 i) ∧
    deltaU F1 = (q + 1) / 4 ∧
    8 * (omegaI F1 0 : ℤ) = ((q : ℤ) - 1) * ((q : ℤ) + 1 - Γ) ∧
    4 * (omegaI F1 1 : ℤ) = ((q : ℤ) - 1) * (2 * (q : ℤ) - 2 + Γ) ∧
    8 * (omegaI F1 2 : ℤ) = ((q : ℤ) - 1) * ((q : ℤ) + 1 - Γ) ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ (q - 3) / 4 → omegaI F1 i = 0) ∧
    omegaI F1 ((q + 1) / 4) = q - 1

end Audit.A1633s12
