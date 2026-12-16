import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s13

noncomputable def cycleCount {n : Nat} (σ : Equiv.Perm (Fin n)) : Nat :=
  σ.cycleType.card

noncomputable def groupAlgebraMul {n : Nat}
    (f g : Equiv.Perm (Fin n) → ℂ) :
    Equiv.Perm (Fin n) → ℂ :=
  fun z => ∑ x, f x * g (x⁻¹ * z)

noncomputable def groupAlgebraOne {n : Nat} : Equiv.Perm (Fin n) → ℂ :=
  fun z => if z = 1 then 1 else 0

noncomputable def groupAlgebraBasis {n : Nat} (x : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) → ℂ :=
  fun z => if z = x then 1 else 0

noncomputable def groupAlgebraDelta {n : Nat}
    (f : Equiv.Perm (Fin n) → ℂ) : ℂ :=
  f 1

noncomputable def omegaSum {n : Nat} (N : Nat) :
    Equiv.Perm (Fin n) → ℂ :=
  fun z =>
    ∑ σ : Equiv.Perm (Fin n),
      ((N : ℂ) ^ ((cycleCount σ : ℤ) - (n : ℤ))) *
      if z = σ then 1 else 0

def permTriple (n : Nat) : Type :=
  Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

noncomputable def twoPointCorrelator (n N1 N2 N3 : Nat)
    (s t : permTriple n) : ℂ :=
  ∑ μ1 : Equiv.Perm (Fin n),
    ∑ μ2 : Equiv.Perm (Fin n),
      (N1 : ℂ) ^ n * (N2 : ℂ) ^ n * (N3 : ℂ) ^ n *
        groupAlgebraDelta
          (groupAlgebraMul
            (groupAlgebraBasis (μ1 * s.1 * μ2 * t.1⁻¹))
            (omegaSum N1)) *
        groupAlgebraDelta
          (groupAlgebraMul
            (groupAlgebraBasis (μ1 * s.2.1 * μ2 * t.2.1⁻¹))
            (omegaSum N2)) *
        groupAlgebraDelta
          (groupAlgebraMul
            (groupAlgebraBasis (μ1 * s.2.2 * μ2 * t.2.2⁻¹))
            (omegaSum N3))

def transformedTriple {n : Nat}
    (γ1 γ2 : Equiv.Perm (Fin n)) (x : permTriple n) : permTriple n :=
  (γ1 * x.1 * γ2, γ1 * x.2.1 * γ2, γ1 * x.2.2 * γ2)

noncomputable def omegaOf {n : Nat} (N1 N2 N3 a : Nat) :
    Equiv.Perm (Fin n) → ℂ :=
  if a = 1 then omegaSum N1 else if a = 2 then omegaSum N2 else omegaSum N3

def claim_1 : Prop :=
  ∀ (n N1 N2 N3 : Nat), 0 < N1 → 0 < N2 → 0 < N3 →
    ∀ (a : Nat) (x : Equiv.Perm (Fin n)),
      (a = 1 ∨ a = 2 ∨ a = 3) →
      groupAlgebraMul (omegaOf N1 N2 N3 a) (groupAlgebraBasis x) =
        groupAlgebraMul (groupAlgebraBasis x) (omegaOf N1 N2 N3 a) ∧
    ∀ (s t : permTriple n)
      (γ1 γ2 γ1' γ2' : Equiv.Perm (Fin n)),
      twoPointCorrelator n N1 N2 N3 s t =
        twoPointCorrelator n N1 N2 N3
          (transformedTriple γ1 γ2 s)
          (transformedTriple γ1' γ2' t)

end Audit.A3132s13
