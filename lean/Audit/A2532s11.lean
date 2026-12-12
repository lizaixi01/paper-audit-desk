import Mathlib

set_option autoImplicit false

namespace Audit.A2532s11

noncomputable def degStir1 (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (if k = 0 then 0 else degStir1 lam n (k - 1)) + ((k : ℝ) * lam - (n : ℝ)) * degStir1 lam n k

noncomputable def daeheeOrder (lam : ℝ) (r n : ℕ) : ℝ :=
  degStir1 lam (n + r) r / (Nat.choose (n + r) n : ℝ)

noncomputable def daehee (lam : ℝ) (n : ℕ) : ℝ :=
  daeheeOrder lam 1 n

noncomputable def multinomialCoeff {r : ℕ} (n : ℕ) (l : Fin r → ℕ) : ℝ :=
  (Nat.factorial n : ℝ) / Finset.prod Finset.univ (fun i => (Nat.factorial (l i) : ℝ))

def claim_1 : Prop :=
  ∀ (n r : ℕ) (lam : ℝ), daeheeOrder lam r n = Finset.sum Finset.univ (fun l : Fin r → Fin (n + 1) => if Finset.sum Finset.univ (fun i => Fin.val (l i)) = n then multinomialCoeff n (fun i => Fin.val (l i)) * Finset.prod Finset.univ (fun i => daehee lam (Fin.val (l i))) else 0)

end Audit.A2532s11
