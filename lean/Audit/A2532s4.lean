import Mathlib

set_option autoImplicit false

namespace Audit.A2532s4

def fallOrd (x : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (x - (k : ℝ))

def fallLam (x lam : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (x - (k : ℝ) * lam)

def S1lam (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (-(n : ℝ)) * S1lam lam n 0
  | n + 1, l + 1 => S1lam lam n l + (((l : ℝ) + 1) * lam - (n : ℝ)) * S1lam lam n (l + 1)

noncomputable def Ddeg (lam x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((Nat.factorial n : ℝ) / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n - k) : ℝ)) *
      (∏ j ∈ Finset.range k, (lam - ((j : ℝ) + 1))) *
      fallOrd x (n - k))

noncomputable def betaAux (lam x : ℝ) : ℕ → List ℝ
  | 0 => [1]
  | n + 1 =>
      let prev := betaAux lam x n
      prev ++ [fallLam x lam (n + 1) -
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (Nat.choose (n + 1) k : ℝ) *
            (fallLam 1 lam (k + 1) / ((k : ℝ) + 1)) *
            (prev[n + 1 - k]?).getD 0]

noncomputable def betaDeg (lam x : ℝ) (n : ℕ) : ℝ :=
  ((betaAux lam x n)[n]?).getD 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam x : ℝ),
    Ddeg lam x n = ∑ m ∈ Finset.range (n + 1), betaDeg lam x m * S1lam lam n m

end Audit.A2532s4
