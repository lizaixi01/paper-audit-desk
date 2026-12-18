import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s15

open scoped BigOperators Pointwise Classical

abbrev F3Space (N : ℕ) := Fin N → ZMod 3

noncomputable def density {N : ℕ} (A : Finset (F3Space N)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ)^N

noncomputable def character (a : ZMod 3) : ℂ :=
  if a = 0 then 1 else
    if a = 1 then -(1/2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
    else -(1/2 : ℂ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I

noncomputable def transform {N : ℕ} (A : Finset (F3Space N)) (x : F3Space N) : ℂ :=
  ((3 : ℂ)^N)⁻¹ * ∑ a ∈ A, character (∑ i, a i * x i)

noncomputable def spectrum {N : ℕ} (A : Finset (F3Space N)) (τ : ℝ) : Finset (F3Space N) :=
  Finset.univ.filter fun x => x ≠ 0 ∧ τ * (density A)^2 ≤ ‖transform A x‖

/-- Definition 1.3, on the subspaces specified in the printed definition. -/
def noStrongIncrements {N : ℕ} (A : Finset (F3Space N)) : Prop :=
  ∀ H : Submodule (ZMod 3) (F3Space N),
    let d := N - Module.finrank (ZMod 3) H
    2 * d ≤ N →
    ((A.filter fun x => x ∈ H).card : ℝ) / (3 : ℝ)^(N - d) ≤
      density A + 20 * (d : ℝ) * density A / (N : ℝ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ ε c τ : ℝ, 0 < ε → 0 < c → 0 < τ →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ A : Finset (F3Space N), noStrongIncrements A →
        c / (N : ℝ)^(1+ε) ≤ density A →
        ∀ W : Submodule (ZMod 3) (F3Space N),
          let d := Module.finrank (ZMod 3) W
          2 * d ≤ N →
          (((spectrum A τ) ∩ Finset.univ.filter (fun x => x ∈ W)).card : ℝ) ≤
            C * (d : ℝ) * (N : ℝ)^(1+2*ε) ∧
          (∑ w ∈ (Finset.univ.filter fun w : F3Space N => w ∈ W ∧ w ≠ 0),
            ‖transform A w‖ ^ 2) ≤ D * (density A)^2 * ((d : ℝ) / (N : ℝ))

end Audit.A3490s15
