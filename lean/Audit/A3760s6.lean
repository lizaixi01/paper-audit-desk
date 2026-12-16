import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3760s6

noncomputable def Pol (S A : Type*) : Type _ := S → A → ℝ

noncomputable def IsPol {S A : Type*} [Fintype A] (π : Pol S A) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a, π s a = 1)

abbrev TransKernel (S A : Type*) := S → A → S → ℝ

noncomputable def IsTransKernel {S A : Type*} [Fintype S] (T : TransKernel S A) : Prop :=
  (∀ s a s', 0 ≤ T s a s') ∧ (∀ s a, ∑ s', T s a s' = 1)

abbrev StateDist (S : Type*) := S → ℝ

noncomputable def IsStateDist {S : Type*} [Fintype S] (ρ : StateDist S) : Prop :=
  (∀ s, 0 ≤ ρ s) ∧ (∑ s, ρ s = 1)

abbrev Samp (S A : Type*) := S × A × ℝ × S

abbrev Data (S A : Type*) := List (Samp S A)

noncomputable def cntSA {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : Data S A) (s : S) (a : A) : ℝ :=
  ((D.filter (fun x => x.1 = s ∧ x.2.1 = a)).length : ℝ)

noncomputable def cntS {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : Data S A) (s : S) : ℝ :=
  ((D.filter (fun x => x.1 = s)).length : ℝ)

noncomputable def cntSAS {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : Data S A) (s : S) (a : A) (s' : S) : ℝ :=
  ((D.filter (fun x => x.1 = s ∧ x.2.1 = a ∧ x.2.2.2 = s')).length : ℝ)

noncomputable def hatPiBeta {S A : Type*} [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Data S A) : Pol S A :=
  fun s a => if cntS D s = 0 then 1 / (Fintype.card A : ℝ) else cntSA D s a / cntS D s

noncomputable def hatT {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]
    (D : Data S A) : TransKernel S A :=
  fun s a s' => if cntSA D s a = 0 then 1 / (Fintype.card S : ℝ)
    else cntSAS D s a s' / cntSA D s a

noncomputable def hatRw {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : Data S A) : S → A → ℝ :=
  fun s a => if cntSA D s a = 0 then 0 else
    (D.foldr (fun x acc => acc + if x.1 = s ∧ x.2.1 = a then x.2.2.1 else 0) 0) / cntSA D s a

noncomputable def IsEmpiricalBehavior {S A : Type*} [Fintype A] [DecidableEq S] [DecidableEq A]
    (πβ : Pol S A) (ρ : StateDist S) (D : Data S A) : Prop :=
  ∀ x, x ∈ D → 0 < ρ x.1 * πβ x.1 x.2.1

noncomputable def Ppol {S A : Type*} (T : TransKernel S A) (π : Pol S A) :
    Matrix (S × A) (S × A) ℝ :=
  fun sa s'a' => T sa.1 sa.2 s'a'.1 * π s'a'.1 s'a'.2

noncomputable def Qpol {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : TransKernel S A) (rw : S → A → ℝ) (γ : ℝ) (π : Pol S A) : S → A → ℝ :=
  fun s a => ∑ s'a', ((1 - γ • Ppol T π)⁻¹) (s, a) s'a' * rw s'a'.1 s'a'.2

noncomputable def Vpol {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : TransKernel S A) (rw : S → A → ℝ) (γ : ℝ) (π : Pol S A) : S → ℝ :=
  fun s => ∑ a, π s a * Qpol T rw γ π s a

noncomputable def Jfun {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : TransKernel S A) (rw : S → A → ℝ) (γ : ℝ) (ρ : StateDist S) (π : Pol S A) : ℝ :=
  ∑ s, ρ s * Vpol T rw γ π s

noncomputable def dPol {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : TransKernel S A) (γ : ℝ) (ρ : StateDist S) (π : Pol S A) : S → ℝ :=
  fun s => (1 - γ) * ∑ s0, ρ s0 * ∑ a0, π s0 a0 * ∑ a, ((1 - γ • Ppol T π)⁻¹) (s0, a0) (s, a)

noncomputable def DCQL {S A : Type*} [Fintype A] (π ν : Pol S A) : S → ℝ :=
  fun s => ∑ a, π s a * (π s a / ν s a - 1)

noncomputable def cqlObj {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : Data S A) (T : TransKernel S A) (rw : S → A → ℝ) (γ α : ℝ) (ρ : StateDist S)
    (π : Pol S A) : ℝ :=
  Jfun (hatT D) (hatRw D) γ ρ π
    - α * (1 / (1 - γ)) * ∑ s, dPol (hatT D) γ ρ π s * DCQL π (hatPiBeta D) s

noncomputable def concEvent {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : TransKernel S A) (rw : S → A → ℝ) (Cr CT : ℝ) (D : Data S A) : Prop :=
  ∀ s a, 0 < cntSA D s a →
    |hatRw D s a - rw s a| ≤ Cr / Real.sqrt (cntSA D s a)
      ∧ (∑ s', |hatT D s a s' - T s a s'|) ≤ CT / Real.sqrt (cntSA D s a)

noncomputable def safeEvent {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (T : TransKernel S A) (rw : S → A → ℝ) (γ Rmax Cr CT α : ℝ) (ρ : StateDist S)
    (πstar : Pol S A) (D : Data S A) : Prop :=
  Jfun T rw γ ρ πstar ≥ Jfun T rw γ ρ (hatPiBeta D)
    - (2 * (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2)
        * ∑ s, dPol (hatT D) γ ρ πstar s *
            (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (cntS D s)
              * Real.sqrt (DCQL πstar (hatPiBeta D) s + 1))
      - (Jfun (hatT D) (hatRw D) γ ρ πstar - Jfun (hatT D) (hatRw D) γ ρ (hatPiBeta D)))

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A]
    (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (Dset : Ω → Data S A)
    (T : TransKernel S A) (rw : S → A → ℝ) (γ Rmax α δ Cr CT : ℝ)
    (ρ : StateDist S) (πβ : Pol S A) (πstar : Ω → Pol S A),
    P Set.univ = 1 →
    IsTransKernel T →
    (∀ s a, |rw s a| ≤ Rmax) →
    0 < γ → γ < 1 →
    0 < δ → δ < 1 →
    0 < α →
    IsStateDist ρ →
    IsPol πβ →
    (∀ ω, IsEmpiricalBehavior πβ ρ (Dset ω)) →
    (∀ ω, ∀ s a, 0 < hatPiBeta (Dset ω) s a) →
    (∀ ω, IsPol (πstar ω)) →
    (∀ ω, ∀ π, IsPol π →
      cqlObj (Dset ω) T rw γ α ρ π ≤ cqlObj (Dset ω) T rw γ α ρ (πstar ω)) →
    ENNReal.ofReal (1 - δ) ≤ P {ω | concEvent T rw Cr CT (Dset ω)} →
    ENNReal.ofReal (1 - δ) ≤
      P {ω | safeEvent T rw γ Rmax Cr CT α ρ (πstar ω) (Dset ω)}

end Audit.A3760s6
