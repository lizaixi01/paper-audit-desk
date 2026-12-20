import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2531s12

open PowerSeries Finset

noncomputable def binomial (a : ℝ) : ℝ⟦X⟧ := binomialSeries ℝ a
theorem expUnit : IsUnit (coeff 1 (exp ℝ - 1)) := by norm_num [coeff_exp]
noncomputable def logarithm (a : ℝ) : ℝ⟦X⟧ :=
  if a=0 then (exp ℝ-1).substInvOfIsUnit expUnit else C a⁻¹ * (binomial a-1)
noncomputable def base (a : ℝ) : ℝ⟦X⟧ := PowerSeries.mk (fun i => coeff (i+1) (logarithm a))
noncomputable def dnumber (a : ℝ) (r n : ℕ) : ℝ := (n.factorial:ℝ)*coeff n (base a ^ r * binomial 0)
noncomputable def multinomial (n : ℕ) {r : ℕ} (e : Fin r → ℕ) : ℝ := (n.factorial:ℝ)/(∏ i, ((e i).factorial:ℝ))
noncomputable def denom {r : ℕ} (e : Fin r → ℕ) : ℝ := ∏ i : Fin r, if i.val+1=r then (1:ℝ)+1 else (e i:ℝ)+1
noncomputable def S1 (n k : ℕ) : ℝ := (n.factorial:ℝ)*coeff n ((logarithm 0)^k)/(k.factorial:ℝ)
noncomputable def first (a : ℝ) (n r m : ℕ) : ℝ :=
  ∑ e ∈ piAntidiag (univ : Finset (Fin r)) m, multinomial n e * ∏ i, dnumber a 1 (e i)
noncomputable def second (a : ℝ) (n r : ℕ) : ℝ :=
  ∑ m ∈ range (n+1), a^m * ∑ e ∈ piAntidiag (univ : Finset (Fin r)) m,
    multinomial m e * (S1 (n+r) (m+r)/denom e)*(((m+r).choose r:ℝ)/((n+r).choose r:ℝ))
def claim_1 : Prop := ∀ (a : ℝ) (n r m : ℕ),
  dnumber a r n = first a n r m ∧ first a n r m = second a n r

end Audit.A2531s12
