import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s30

open scoped BigOperators Classical

noncomputable def codeMap (K F : Type) [Field K] [Field F] [Fintype F] [Algebra K F]
    (α : Fˣ) (N : ℕ) : F →ₗ[K] (Fin ((Fintype.card F-1)/N) → K) :=
  LinearMap.pi (fun j => (Algebra.trace K F).comp
    (LinearMap.mulRight K (((α:F)^N)^(j:ℕ))))

noncomputable def code (K F : Type) [Field K] [Field F] [Fintype F] [Algebra K F]
    (α : Fˣ) (N : ℕ) : Submodule K (Fin ((Fintype.card F-1)/N) → K) :=
  LinearMap.range (codeMap K F α N)

def weight {K : Type} [Zero K] [DecidableEq K] {n : ℕ} (v : Fin n → K) :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def enumerator {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Polynomial ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v => v ∈ C), Polynomial.X^(weight v)

def minimumWeight {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    (C : Submodule K (Fin n → K)) (d : ℕ) : Prop :=
  (∀ v ∈ C, v ≠ 0 → d ≤ weight v) ∧ ∃ v ∈ C, v ≠ 0 ∧ weight v = d

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K F : Type) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [DecidableEq F] [Algebra K F],
    Fintype.card K = 3 → Fintype.card F = 3^55 →
    ∀ α : Fˣ, (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
    let C := code K F α 121
    enumerator C =
      1 + Polynomial.C 6 * Polynomial.X ^ 961152677733830625644778 +
          Polynomial.C 55 * Polynomial.X ^ 961152677735964537698190 +
          Polynomial.C 55 * Polynomial.X ^ 961152677736445713945528 +
          Polynomial.C 5 * Polynomial.X ^ 961152677738914357301436 ∧
    (Fintype.card F-1)/121 = 1441729016604299000588186 ∧
    Module.finrank K C = 55 ∧ minimumWeight C 961152677733830625644778

end Audit.A3443s30
