import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s4

def Adjacent {E : Type*} {n : ℕ} (d d' : Fin n → E) : Prop :=
  ∃ i : Fin n, ∀ j : Fin n, j ≠ i → d j = d' j

noncomputable def probSet {E R Aux : Type*} {n : ℕ} [Countable R]
    (M : Aux → (Fin n → E) → R → ℝ) (aux : Aux) (d : Fin n → E) (S : Set R) : ℝ :=
  ∑' o : S, M aux d o.1

def IsEpsDP {E R Aux : Type*} {n : ℕ} [Countable R]
    (M : Aux → (Fin n → E) → R → ℝ) (ε : ℝ) : Prop :=
  ∀ (aux : Aux) (d d' : Fin n → E), Adjacent d d' → ∀ S : Set R,
    probSet M aux d S ≤ Real.exp ε * probSet M aux d' S

noncomputable def privacyLoss {R : Type*} (p q : R → ℝ) (o : R) : ℝ :=
  Real.log (p o / q o)

noncomputable def alpha_aux {E R Aux : Type*} {n : ℕ} [Countable R]
    (M : Aux → (Fin n → E) → R → ℝ) (lam : ℝ) (aux : Aux) (d d' : Fin n → E) : ℝ :=
  Real.log (∑' o : R, M aux d o * Real.exp (lam * privacyLoss (M aux d) (M aux d') o))

noncomputable def alpha_lambda {E R Aux : Type*} {n : ℕ} [Countable R]
    (M : Aux → (Fin n → E) → R → ℝ) (lam : ℝ) : ℝ :=
  ⨆ aux : Aux, ⨆ d : Fin n → E, ⨆ d' : Fin n → E, ⨆ _ : Adjacent d d',
    alpha_aux M lam aux d d'

def claim_1 : Prop :=
  ∀ {E R Aux : Type*} {n : ℕ} [Countable R] (M : Aux → (Fin n → E) → R → ℝ) (ε : ℝ),
    IsEpsDP M ε → ∀ lam : ℝ, lam > 0 →
      alpha_lambda M lam ≤ lam * ε * (Real.exp ε - 1) + lam ^ 2 * ε ^ 2 * Real.exp (2 * ε) / 2

end Audit.A3221s4
