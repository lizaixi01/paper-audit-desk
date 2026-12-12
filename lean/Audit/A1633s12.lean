import Mathlib

set_option autoImplicit false

namespace Audit.A1633s12

def quadChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

def gammaVal {K : Type} [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  Finset.sum Finset.univ fun x : K => quadChar (x * (x + 1) * (x + 4))

def nessHelleseth {K : Type} [Field K] [Fintype K] (u : K) (x : K) : K :=
  u * x ^ ((Fintype.card K - 1) / 2 - 1) + x ^ (Fintype.card K - 2)

def deltaFun {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  (Finset.univ.filter fun x : K => F (x + a) - F x = b).card

def diffUnif {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : ℕ :=
  (Finset.univ.filter fun a : K => a ≠ 0).sup fun a => Finset.univ.sup fun b => deltaFun F a b

def omegaVal {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun q : K × K => q.1 ≠ 0 ∧ deltaFun F q.1 q.2 = i).card

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 0 < n → Odd n → p % 4 = 3 → p ^ n % 4 = 3 → 7 ≤ p ^ n →
    Fintype.card K = p ^ n →
    diffUnif (nessHelleseth (1 : K)) = diffUnif (nessHelleseth (-1 : K)) ∧
    (∀ i : ℕ, omegaVal (nessHelleseth (1 : K)) i = omegaVal (nessHelleseth (-1 : K)) i) ∧
    diffUnif (nessHelleseth (1 : K)) = (p ^ n + 1) / 4 ∧
    diffUnif (nessHelleseth (-1 : K)) = (p ^ n + 1) / 4 ∧
    (↑(omegaVal (nessHelleseth (1 : K)) 0) : ℚ) =
      (((p : ℚ) ^ n - 1) * ((p : ℚ) ^ n + 1 - ↑(gammaVal (K := K))) / 8) ∧
    (↑(omegaVal (nessHelleseth (1 : K)) 1) : ℚ) =
      (((p : ℚ) ^ n - 1) * (2 * (p : ℚ) ^ n - 2 + ↑(gammaVal (K := K))) / 4) ∧
    (↑(omegaVal (nessHelleseth (1 : K)) 2) : ℚ) =
      (((p : ℚ) ^ n - 1) * ((p : ℚ) ^ n + 1 - ↑(gammaVal (K := K))) / 8) ∧
    omegaVal (nessHelleseth (1 : K)) 3 = 0 ∧
    (∀ i : ℕ, 3 ≤ i → i ≤ (p ^ n - 3) / 4 → omegaVal (nessHelleseth (1 : K)) i = 0) ∧
    omegaVal (nessHelleseth (1 : K)) ((p ^ n + 1) / 4) = p ^ n - 1

end Audit.A1633s12
