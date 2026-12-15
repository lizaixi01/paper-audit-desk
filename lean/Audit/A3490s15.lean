import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s15

noncomputable def e3 (t : ZMod 3) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t.val : ℕ) : ℂ) / 3)

noncomputable def dot3 (N : ℕ) (a x : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def fhat (N : ℕ) (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  (1 / (3 : ℂ) ^ N) * ∑ a ∈ A, e3 (dot3 N a x)

open scoped Classical in
def claim_1 : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (K : ℝ), 0 < K →
      ∀ (N : ℕ) (ε ρ : ℝ) (A : Finset (Fin N → ZMod 3)),
        0 < ε →
        (A.card : ℝ) = ρ * (3 : ℝ) ^ N →
        (A.card : ℝ) ≥ K * (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) →
        (∀ a ∈ A, ∀ b ∈ A, ∀ b' ∈ A, a ≠ b → a ≠ b' → b ≠ b' → a + b + b' ≠ 0) →
        (∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
          ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) ≤ (N : ℝ) / 2 →
          ((A.filter (fun a => a ∈ V)).card : ℝ) /
              ((Finset.univ.filter (fun x : Fin N → ZMod 3 => x ∈ V)).card : ℝ)
            ≤ ρ + 20 * ((N : ℝ) - (Module.finrank (ZMod 3) V : ℝ)) * ρ / (N : ℝ)) →
        ∀ W : Submodule (ZMod 3) (Fin N → ZMod 3),
          (Module.finrank (ZMod 3) W : ℝ) ≤ (N : ℝ) / 2 →
          (((Finset.univ.filter
              (fun x : Fin N → ZMod 3 => x ≠ 0 ∧ c * ρ ^ 2 ≤ ‖fhat N A x‖)).filter
              (fun x => x ∈ W)).card : ℝ)
            ≤ C * (Module.finrank (ZMod 3) W : ℝ) * (N : ℝ) ^ (1 + 2 * ε)
          ∧ (∑ w ∈ Finset.univ.filter (fun w : Fin N → ZMod 3 => w ∈ W ∧ w ≠ 0),
              ‖fhat N A w‖ ^ 2)
            ≤ C * ρ ^ 2 * ((Module.finrank (ZMod 3) W : ℝ) / (N : ℝ))

end Audit.A3490s15
