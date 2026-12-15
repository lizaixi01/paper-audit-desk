import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3735s6

noncomputable def cntSA (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℕ :=
  (D.filter (fun t => t.1 = s ∧ t.2.1 = a)).length

noncomputable def cntS (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) : ℕ :=
  (D.filter (fun t => t.1 = s)).length

noncomputable def cntSAS (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℕ :=
  (D.filter (fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s')).length

noncomputable def rhat (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  ((D.filter (fun t => t.1 = s ∧ t.2.1 = a)).map (fun t => t.2.2.1)).sum /
    (cntSA S A D s a : ℝ)

noncomputable def That (S A : Type) [Fintype S] [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  (cntSAS S A D s a s' : ℝ) / (cntSA S A D s a : ℝ)

noncomputable def pihatbeta (S A : Type) [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (cntSA S A D s a : ℝ) / (cntS S A D s : ℝ)

def IsPolicy (S A : Type) [Fintype A] (p : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ p s a) ∧ (∀ s, ∑ a, p s a = 1)

noncomputable def Pmat (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    (T : S → A → S → ℝ) (p : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, p s a * T s a s'

noncomputable def Jret (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    (γ : ℝ) (ρ : S → ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ) (p : S → A → ℝ) : ℝ :=
  ∑ s0, ρ s0 * ∑ s, ((1 - γ • Pmat S A T p)⁻¹) s0 s * ∑ a, p s a * r s a

noncomputable def dstate (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    (γ : ℝ) (ρ : S → ℝ) (T : S → A → S → ℝ) (p : S → A → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑ s0, ρ s0 * ((1 - γ • Pmat S A T p)⁻¹) s0 s

noncomputable def DCQL (S A : Type) [Fintype A] (p q : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, p s a * (p s a / q s a - 1)

noncomputable def cqlObj (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (γ : ℝ) (ρ : S → ℝ) (D : List (S × A × ℝ × S)) (α : ℝ) (p : S → A → ℝ) : ℝ :=
  Jret S A γ ρ (rhat S A D) (That S A D) p -
    α * (1 / (1 - γ)) *
      ∑ s, dstate S A γ ρ (That S A D) p s * DCQL S A p (pihatbeta S A D) s

noncomputable def zetaVal (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (γ Rmax Cr CT : ℝ) (ρ : S → ℝ) (D : List (S × A × ℝ × S)) (p : S → A → ℝ) : ℝ :=
  2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
      ∑ s, dstate S A γ ρ (That S A D) p s *
        (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (cntS S A D s : ℝ) *
          Real.sqrt (DCQL S A p (pihatbeta S A D) s + 1)) -
    (Jret S A γ ρ (rhat S A D) (That S A D) p -
      Jret S A γ ρ (rhat S A D) (That S A D) (pihatbeta S A D))

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty S]
    [Nonempty A],
  ∀ (T : S → A → S → ℝ) (r : S → A → ℝ) (γ Rmax : ℝ) (ρ : S → ℝ)
    (D : List (S × A × ℝ × S)) (δ Cr CT α : ℝ) (pstar : S → A → ℝ),
    (∀ s a, 0 ≤ T s a) →
    (∀ s a, ∑ s', T s a s' = 1) →
    0 < γ → γ < 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s, 0 ≤ ρ s) →
    (∑ s, ρ s = 1) →
    0 < δ → δ < 1 →
    (∀ s, 0 < cntS S A D s) →
    (∀ s a, 0 < pihatbeta S A D s a) →
    (∀ s a, |rhat S A D s a - r s a| ≤ Cr / Real.sqrt (cntSA S A D s a : ℝ)) →
    (∀ s a, ∑ s', |That S A D s a s' - T s a s'| ≤
      CT / Real.sqrt (cntSA S A D s a : ℝ)) →
    IsPolicy S A pstar →
    (∀ p, IsPolicy S A p → cqlObj S A γ ρ D α p ≤ cqlObj S A γ ρ D α pstar) →
    Jret S A γ ρ r T pstar ≥ Jret S A γ ρ r T (pihatbeta S A D) -
      zetaVal S A γ Rmax Cr CT ρ D pstar

end Audit.A3735s6
