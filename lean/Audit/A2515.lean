import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A2515

open Finset

noncomputable def baseF (u t : ℂ) := 1 / (Complex.exp t - u)

noncomputable def H (u : ℂ) (n : ℕ) :=
  iteratedDeriv n (fun t : ℂ => (1-u) / (Complex.exp t - u)) 0

noncomputable def parts : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => ∑ j ∈ range n, parts k (n-(j+1)) / ((j:ℂ)+1)

noncomputable def weighted (N top : ℕ) (f : ℕ → ℂ) :=
  ∑ k ∈ range top, parts (k+1) N / (Nat.factorial (k+1) : ℂ) * f k

noncomputable def rhsH (u : ℂ) (N n : ℕ) :=
  (N:ℂ) * ((1-u)/u)^(N-1) * weighted N N (fun k => H u (n+k))

noncomputable def rawProduct (u : ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | N+1, n => ∑ i ∈ range (n+1),
      H u i / (Nat.factorial i : ℂ) * rawProduct u N (n-i)

noncomputable def orderH (u : ℂ) (N n : ℕ) :=
  (Nat.factorial n : ℂ) * rawProduct u N n

noncomputable def polyH (u x : ℂ) (N n : ℕ) :=
  (Nat.factorial n : ℂ) * ∑ i ∈ range (n+1),
    rawProduct u N i * (x^(n-i) / (Nat.factorial (n-i) : ℂ))

noncomputable def printedMultinomialConvolution (u : ℂ) (N n : ℕ) :=
  (Nat.factorial n : ℂ) * ∑ i ∈ range (n+1),
    rawProduct u (N-1) (n-i) * (H u i / (i.factorial.factorial:ℂ))

def claim_1 : Prop :=
  ∀ u : ℂ, u ≠ 1 → u ≠ 0 → ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ,
    orderH u N n = rhsH u N n

def claim_2 : Prop :=
  ∀ u : ℂ, u ≠ 1 →
    (∀ N : ℕ, 1 ≤ N → ∀ l : ℕ,
      iteratedDeriv l (fun t => baseF u t ^ N) 0 = 1/(1-u)^N * orderH u N l) ∧
    (∀ l : ℕ, iteratedDeriv l (baseF u) 0 = 1/(1-u) * H u l) ∧
    (∀ k l : ℕ, iteratedDeriv l (iteratedDeriv k (baseF u)) 0 = H u (l+k))

def claim_3 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 1 ≤ N → u^(N-1) ≠ 0 →
    ∀ t : ℂ, Complex.exp t ≠ u →
    baseF u t ^ N = (N:ℂ) / u^(N-1) *
      weighted N N (fun k => iteratedDeriv k (baseF u) t)

def claim_4 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 1 ≤ N → u^(N-1) ≠ 0 →
    ∀ t x : ℂ, Complex.exp t ≠ u →
    baseF u t ^ N * Complex.exp (t*x) = (N:ℂ) / u^(N-1) *
      weighted N (N+1) (fun k => iteratedDeriv k (baseF u) t * Complex.exp (t*x))

def claim_5 : Prop :=
  ∀ u : ℂ, u ≠ 1 → u ≠ 0 → ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ,
    printedMultinomialConvolution u N n = rhsH u N n

def claim_6 : Prop :=
  ∀ u : ℂ, u ≠ 1 → u ≠ 0 → ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, ∀ x : ℂ,
    polyH u x N n = (N:ℂ) * ((1-u)/u)^(N-1) *
      weighted N N (fun k => ∑ m ∈ range (n+1),
        (n.choose m : ℂ) * H u (m+k) * x^(n-m))

def claim_7 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, ∀ x : ℂ,
    polyH u x N n = ∑ l ∈ range (n+1), (n.choose l : ℂ) * x^(n-l) * orderH u N l

noncomputable def expanded (u : ℂ) : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | N+1, n => ∑ i ∈ range (n+1),
      (n.choose i : ℂ) * H u i * expanded u N (n-i)

def claim_8 : Prop :=
  ∀ u : ℂ, u ≠ 1 → ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, ∀ x : ℂ,
    polyH u x N n = ∑ l ∈ range (n+1),
      (n.choose l : ℂ) * expanded u N l * x^(n-l)

theorem dF_zero : iteratedDeriv 1 (baseF 2) 0 = -1 := by
  rw [iteratedDeriv_one]
  have h := (Complex.hasDerivAt_exp (0:ℂ)).sub_const (2:ℂ)
  have d := (h.inv (by norm_num)).deriv
  unfold baseF
  simp only [one_div]
  exact d.trans (by norm_num)

theorem h_one : H 2 1 = 1 := by
  unfold H
  rw [iteratedDeriv_one]
  have h := (Complex.hasDerivAt_exp (0:ℂ)).sub_const (2:ℂ)
  have d := ((h.inv (by norm_num)).const_mul (1-2:ℂ)).deriv
  simp only [div_eq_mul_inv]
  exact d.trans (by norm_num)

theorem h_zero : H 2 0 = 1 := by norm_num [H]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have a := h 2 (by norm_num) (by norm_num) 2 (by decide) 0
  norm_num [orderH, rawProduct, rhsH, weighted, parts, sum_range_succ,
    Nat.factorial, h_zero, h_one] at a

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have a := (h 2 (by norm_num)).2.2 0 0
  norm_num [baseF, h_zero] at a

theorem f_zero : baseF 2 0 = -1 := by norm_num [baseF]

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have a := h 2 (by norm_num) 2 (by decide) (by norm_num) 0 (by norm_num)
  norm_num [weighted, parts, sum_range_succ, Nat.factorial, dF_zero, f_zero] at a

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have a := h 2 (by norm_num) 2 (by decide) (by norm_num) 0 0 (by norm_num)
  norm_num [weighted, parts, sum_range_succ, Nat.factorial, dF_zero, f_zero] at a

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have a := h 2 (by norm_num) (by norm_num) 2 (by decide) 0
  norm_num [printedMultinomialConvolution, rawProduct, rhsH, weighted, parts, sum_range_succ,
    Nat.factorial, h_zero, h_one] at a

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have a := h 2 (by norm_num) (by norm_num) 2 (by decide) 0 0
  norm_num [polyH, rawProduct, weighted, parts, sum_range_succ,
    Nat.factorial, h_zero, h_one] at a

theorem facSplit {n i : ℕ} (h : i ≤ n) :
    (n.factorial:ℂ) = (n.choose i : ℂ) * i.factorial * (n-i).factorial := by
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial h).symm

theorem prove_claim_7 : claim_7 := by
  intro u _ N _ n x
  unfold polyH orderH
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hz : ((n-i).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [facSplit hi']
  field_simp

theorem expanded_eq (u : ℂ) (N n : ℕ) :
    expanded u N n = (n.factorial:ℂ) * rawProduct u N n := by
  induction N generalizing n with
  | zero =>
    cases n <;> simp [expanded, rawProduct]
  | succ N ih =>
    rw [expanded, rawProduct, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hz : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [ih, facSplit hi']
    field_simp

theorem prove_claim_8 : claim_8 := by
  intro u hu N hN n x
  rw [prove_claim_7 u hu N hN n x]
  apply sum_congr rfl
  intro i _
  rw [expanded_eq, orderH]
  ring

theorem check_other_convention :
    expanded 2 2 0 ≠ rhsH 2 2 0 := by
  norm_num [expanded, rhsH, weighted, parts, sum_range_succ,
    Nat.factorial, h_zero, h_one]

end Audit.A2515
