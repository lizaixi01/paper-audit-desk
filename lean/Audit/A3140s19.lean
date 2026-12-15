import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s19

open scoped Classical

noncomputable def wt {ι : Type*} [Fintype ι] {p : ℕ} (c : ι → ZMod p) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

noncomputable def IsLinearCodeWithWeights {ι : Type*} [Fintype ι] (p : ℕ)
    (C : Submodule (ZMod p) (ι → ZMod p)) (ws : Finset ℕ) : Prop :=
  (∀ c ∈ C, wt c = 0 ∨ wt c ∈ ws) ∧ (∀ w ∈ ws, ∃ c ∈ C, wt c = w) ∧ 0 ∉ ws

def claim_1 : Prop :=
  ∀ (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) (hme : m % 2 = 0)
    (K : Type) [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
    (hK : Fintype.card K = p ^ m)
    (Q : K → ZMod p)
    (hQ0 : Q 0 = 0)
    (hQhom : ∀ (a : ZMod p) (x : K), Q (a • x) = a ^ 2 * Q x)
    (hQpol : ∃ B : K → K → ZMod p,
      (∀ x y : K, B x y = B y x) ∧
      (∀ x y z : K, B (x + y) z = B x z + B y z) ∧
      (∀ (a : ZMod p) (x y : K), B (a • x) y = a * B x y) ∧
      (∀ x y : K, Q (x + y) = Q x + Q y + B x y) ∧
      (∀ y : K, (∀ x : K, B x y = 0) → y = 0))
    (hQbent : ∀ b : K,
      ‖∑ x : K, Complex.exp (2 * Real.pi * Complex.I *
        ((Q x - Algebra.trace (ZMod p) K (b * x)).val : ℂ) / p)‖
        = (p : ℝ) ^ ((m : ℝ) / 2))
    (Dbar : Finset K)
    (hD1 : ∀ d ∈ Dbar, d ≠ 0 ∧ Q d = 0)
    (hD2 : ∀ x : K, x ≠ 0 → Q x = 0 →
      ∃ d ∈ Dbar, ∃ a : ZMod p, a ≠ 0 ∧ x = a • d)
    (hD3 : ∀ d₁ ∈ Dbar, ∀ d₂ ∈ Dbar, d₁ ≠ d₂ →
      ∀ a : ZMod p, a ≠ 0 → d₂ ≠ a • d₁)
    (ε : ℤ),
      ((Dbar.card : ℤ) * (p - 1) =
        (p : ℤ) ^ (m - 1) + ε * (p - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1) →
      (ε = 1 ∨ ε = -1) ∧
      (Dbar.card : ℤ) =
        ((p : ℤ) ^ (m - 1) - 1) / (p - 1) + ε * (p : ℤ) ^ ((m - 2) / 2) ∧
      let C : Submodule (ZMod p) (Dbar → ZMod p) :=
        Submodule.span (ZMod p) (Set.range fun b : K =>
          fun i : Dbar => Algebra.trace (ZMod p) K (b * (i : K)))
      Module.finrank (ZMod p) C = m ∧
      IsLinearCodeWithWeights p C
        {p ^ (m - 2), (p ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2)).toNat} ∧
      Set.ncard {c : Dbar → ZMod p | c ∈ C ∧ wt c = 0} = 1 ∧
      Set.ncard {c : Dbar → ZMod p | c ∈ C ∧ wt c = p ^ (m - 2)} =
        ((p : ℤ) ^ (m - 1) + ε * (p - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1).toNat ∧
      Set.ncard {c : Dbar → ZMod p |
          c ∈ C ∧ wt c = (p ^ (m - 2) + ε * (p : ℤ) ^ ((m - 2) / 2)).toNat} =
        ((p - 1) * ((p : ℤ) ^ (m - 1) - ε * (p : ℤ) ^ ((m - 2) / 2))).toNat

end Audit.A3140s19
