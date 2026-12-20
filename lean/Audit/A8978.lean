import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8978

open Polynomial

noncomputable def rootsDesc (f : ℝ[X]) : List ℝ := (f.roots.sort (· ≤ ·)).reverse

def chainGe : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≤ a ∧ chainGe (b :: rest)

def zipAlt : List ℝ → List ℝ → List ℝ
  | [], v => v
  | u, [] => u
  | u1 :: us, v1 :: vs => u1 :: v1 :: zipAlt us vs

noncomputable def interlaces (g f : ℝ[X]) : Prop :=
  (g = 0 ∧ f.Splits) ∨ (f = 0 ∧ g.Splits) ∨
    (g ≠ 0 ∧ f ≠ 0 ∧ f.Splits ∧ g.Splits ∧ 0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
      ((rootsDesc g).length = (rootsDesc f).length ∨
        (rootsDesc g).length + 1 = (rootsDesc f).length) ∧
      chainGe (zipAlt (rootsDesc f) (rootsDesc g)))

noncomputable def interlacingFam {n : ℕ} (f : Fin n → ℝ[X]) : Prop :=
  ∀ i j : Fin n, i < j → interlaces (f i) (f j)

def claim_1 : Prop :=
  ∀ (p q : ℕ) (f : Fin q → ℝ[X]) (t : Fin p → ℕ) (a : Fin p → ℝ[X]),
    (ht : ∀ i : Fin p, 1 ≤ t i ∧ t i ≤ q) →
    (∀ i j, i < j → t i ≤ t j) →
    (∀ i, a i = 1 ∨ a i = 1 + X) →
    (∀ i j, i < j → t i = t j → ¬ (a i = 1 + X ∧ a j = 1)) →
    (∀ j d, 0 ≤ (f j).coeff d) →
    interlacingFam f →
    ∀ g0 : ℝ[X], interlacingFam (Fin.cons g0 (fun i : Fin p =>
      X * (∑ j ∈ Finset.univ.filter (fun j : Fin q => (j : ℕ) < t i - 1), f j) +
      a i * f ⟨t i - 1, by have h := ht i; omega⟩ +
      ∑ j ∈ Finset.univ.filter (fun j : Fin q => t i ≤ (j : ℕ)), f j))

end Audit.A8978
