import Mathlib

set_option autoImplicit false

namespace Audit.A2532s9

noncomputable def degFall (x lam : ℝ) (n : ℕ) : ℝ :=
  Finset.prod (Finset.range n) (fun i : ℕ => x - (i : ℝ) * lam)
noncomputable def ordFall (x : ℝ) (n : ℕ) : ℝ :=
  Finset.prod (Finset.range n) (fun i : ℕ => x - (i : ℝ))
noncomputable def stirlingSecondDeg : ℕ → ℕ → ℝ → ℝ
  | 0, k, lam => if k = 0 then 1 else 0
  | (n + 1), k, lam => ((k : ℝ) - (n : ℝ) * lam) * stirlingSecondDeg n k lam + (if k = 0 then 0 else stirlingSecondDeg n (k - 1) lam)
noncomputable def expNumA (lam : ℝ) (i : ℕ) : ℝ :=
  degFall 1 lam (i + 1) / ((i : ℝ) + 1)
noncomputable def powExpNumA (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | (r + 1), i => Finset.sum (Finset.range (i + 1)) (fun j : ℕ => (Nat.choose i j : ℝ) * expNumA lam j * powExpNumA lam r (i - j))
noncomputable def logExpNum (lam : ℝ) (i : ℕ) : ℝ :=
  Finset.prod (Finset.range i) (fun j : ℕ => lam - ((j : ℝ) + 1)) / ((i : ℝ) + 1)
noncomputable def powLogExpNum (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | (r + 1), i => Finset.sum (Finset.range (i + 1)) (fun j : ℕ => (Nat.choose i j : ℝ) * logExpNum lam j * powLogExpNum lam r (i - j))
noncomputable def daeheePolyDeg (r : ℕ) (lam x : ℝ) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (Nat.choose n k : ℝ) * powLogExpNum lam r k * ordFall x (n - k))
noncomputable def betaAuxDeg (r : ℕ) (lam x : ℝ) : ℕ → ℕ → ℝ
  | 0, n => degFall x lam n
  | (b + 1), n => degFall x lam n - Finset.sum (Finset.range n) (fun j : ℕ => (Nat.choose n j : ℝ) * powExpNumA lam r (n - j) * betaAuxDeg r lam x b j)
noncomputable def betaPolyDeg (r : ℕ) (lam x : ℝ) (n : ℕ) : ℝ :=
  betaAuxDeg r lam x (n + 1) n
def claim_1 : Prop :=
  ∀ (n r : ℕ) (lam x : ℝ), lam ≠ 0 → 0 < r →
    betaPolyDeg r lam x n = Finset.sum (Finset.range (n + 1)) (fun k : ℕ => daeheePolyDeg r lam x k * stirlingSecondDeg n k lam)

end Audit.A2532s9
