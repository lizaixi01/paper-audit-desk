import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2789s4

open scoped BigOperators

def monomialIdeal {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin 2) K)) : Prop :=
  ∃ exps : Set (Fin 2 →₀ ℕ), I = Ideal.span ((fun e => MvPolynomial.monomial e (1:K)) '' exps)
def graded {K : Type} [Field K] (I : ℕ → Ideal (MvPolynomial (Fin 2) K)) : Prop :=
  (∀ m : ℕ, 1 ≤ m → monomialIdeal (I m)) ∧
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → I p * I q ≤ I (p+q)) ∧
  (∃ m : ℕ, 1 ≤ m ∧ I m ≠ ⊥)
noncomputable def exponentPoint (e : Fin 2 →₀ ℕ) : Fin 2 → ℝ := fun i => (e i:ℝ)
noncomputable def newtonIdeal {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin 2) K)) : Set (Fin 2 → ℝ) :=
  convexHull ℝ {u | ∃ e : Fin 2 →₀ ℕ, u = exponentPoint e ∧ MvPolynomial.monomial e (1:K) ∈ I}
noncomputable def newtonBody {K : Type} [Field K] (I : ℕ → Ideal (MvPolynomial (Fin 2) K)) : Set (Fin 2 → ℝ) :=
  closure (⋃ (m : ℕ) (_ : 1 ≤ m), (fun u => (1/(m:ℝ)) • u) '' newtonIdeal (I m))
noncomputable def polynomialVal {K : Type} [Field K] (w : Fin 2 → ℝ) (f : MvPolynomial (Fin 2) K) : ℝ :=
  sInf ((fun e : Fin 2 →₀ ℕ => ∑ i : Fin 2, (e i:ℝ)*w i) '' (f.support : Set (Fin 2 →₀ ℕ)))
noncomputable def idealVal {K : Type} [Field K] (w : Fin 2 → ℝ) (I : Ideal (MvPolynomial (Fin 2) K)) : ℝ :=
  sInf ((fun f => polynomialVal w f) '' {f : MvPolynomial (Fin 2) K | f ∈ I ∧ f ≠ 0})
noncomputable def gradedVal {K : Type} [Field K] (w : Fin 2 → ℝ) (I : ℕ → Ideal (MvPolynomial (Fin 2) K)) : ℝ :=
  sInf {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ I m ≠ ⊥ ∧ r = idealVal w (I m)/(m:ℝ)}
def claim_1 : Prop := ∀ (K : Type) [Field K] [CharZero K],
  ∃ I : ℕ → Ideal (MvPolynomial (Fin 2) K), graded I ∧
    newtonBody I = {u : Fin 2 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 1 ≤ (u 0+1)*u 1} ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → gradedVal (fun i => if i=0 then a else b) I = 2*Real.sqrt (a*b)-a

end Audit.A2789s4
