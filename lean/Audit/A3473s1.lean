import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s1

open scoped BigOperators

noncomputable def rank {F : Type} [Field F] {s : ℕ}
    (Q : QuadraticForm F (Fin s → F)) : ℕ :=
  Module.finrank F (Fin s → F) - Module.finrank F Q.polarBilin.ker

noncomputable def primitiveRoot (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p e s : ℕ) [Fact p.Prime], Odd p → 0 < e → Odd s → 3 ≤ s →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F],
      Fintype.card F = p^e →
      ∀ (Q : QuadraticForm F (Fin s → F)) (r : ℕ)
        (T : (Fin s → F) ≃ₗ[F] (Fin s → F)) (d : Fin s → F),
        rank Q = r →
        (∀ x, Q x = ∑ i : Fin s, d i * (T x i)^2) →
        (Finset.univ.filter (fun i : Fin s => d i ≠ 0)).card = r →
        let delta := ∏ i ∈ Finset.univ.filter (fun i : Fin s => d i ≠ 0), d i
        let q := p^e
        ∑ x : Fin s → F, (primitiveRoot p)^(Algebra.trace (ZMod p) F (Q x)).val =
          if q % 4 = 1 then
            ((quadraticChar F delta : ℤ) : ℂ) * ((q:ℝ)^((s:ℝ)-(r:ℝ)/2) : ℝ)
          else
            ((quadraticChar F delta : ℤ) : ℂ) * Complex.I^r * ((q:ℝ)^((s:ℝ)-(r:ℝ)/2) : ℝ)

end Audit.A3473s1
