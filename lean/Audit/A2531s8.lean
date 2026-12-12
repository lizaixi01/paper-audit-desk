import Mathlib

set_option autoImplicit false

namespace Audit.A2531s8

noncomputable def logLamCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  Finset.prod (Finset.Icc 1 n) (fun k => lam - (k : ℝ)) / ((Nat.factorial (n + 1) : ℝ))
noncomputable def stirlingOneLam (lam : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun l => if l = 0 then 1 else 0
  | n + 1 => fun l => ((l : ℝ) * lam - (n : ℝ)) * stirlingOneLam lam n l + (if l = 0 then 0 else stirlingOneLam lam n (l - 1))
noncomputable def daeheeCoeff (lam : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n => if n = 0 then 1 else 0
  | r + 1 => fun n => Finset.sum (Finset.range (n + 1)) (fun k => logLamCoeff lam k * daeheeCoeff lam r (n - k))
noncomputable def daeheeOrderLam (n : ℕ) (lam : ℝ) (r : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * daeheeCoeff lam r n
noncomputable def claim_1 : Prop :=
  ∀ (n r : ℕ) (lam : ℝ),
    daeheeOrderLam n lam r =
      (1 / ((Nat.choose (n + r) n : ℝ))) * stirlingOneLam lam (n + r) r

end Audit.A2531s8
