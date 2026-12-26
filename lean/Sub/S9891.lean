import Audit.A2687
import Audit.A2687s6
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Tauto
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9891

open Audit.A2687 Audit.A2687s6 MeasureTheory Finset
open scoped Classical

theorem eqA (ψ : ℕ → ℝ) (q : ℕ) : paperA ψ q = events ψ q := by
  ext x
  simp only [paperA,events,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop,
    Nat.Coprime,and_assoc]

theorem eqProduct (ψ : ℕ → ℝ) (q r : ℕ) : paperProduct ψ q r =
    ∏ p ∈ (coprimePart q r).primeFactors.filter
        (fun p : ℕ => Mqr ψ q r / Nat.gcd q r < (p : ℝ)), (1 + 1 / (p : ℝ)) := by
  have h : coprimePart q r = q*r/(Nat.gcd q r)^2 := by
    rw [coprimePart,pow_two,Nat.div_mul_div_comm (Nat.gcd_dvd_left q r) (Nat.gcd_dvd_right q r)]
  rw [paperProduct,← h,← Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  apply Finset.ext
  intro p
  rw [Finset.mem_filter,Finset.mem_filter,Nat.mem_divisors,Nat.mem_primeFactors,paperM,Mqr]
  tauto

theorem nonnegRatio (X Y : Set ℝ) :
    0 ≤ volume.real (X ∩ Y) / (volume.real X * volume.real Y) :=
  div_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)

theorem solution : Audit.A2687.claim_6 ↔ Audit.A2687s6.claim_1 := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro ψ q r hq hr hne hψ
    have he := h ψ hψ q r hq hr hne
    rw [abs_of_nonneg (nonnegRatio _ _),mul_assoc] at he
    rw [eqA,eqA,eqProduct]
    exact he
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro ψ hψ q r hq hr hne
    have he := h ψ q r hq hr hne hψ
    rw [eqA,eqA,eqProduct] at he
    rw [abs_of_nonneg (nonnegRatio _ _),mul_assoc]
    exact he

end Sub.S9891
