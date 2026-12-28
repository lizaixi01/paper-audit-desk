import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s6

def IsSpanningSet.{u} (k : Type u) {V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (M : Finset V) : Prop :=
  Submodule.span k {w : V | w ∈ M} = ⊤

def IsBasisIn.{u} (k : Type u) {V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (M : Finset V) (B : Finset {w : V // w ∈ M}) : Prop :=
  LinearIndependent k (fun z : {y : {w : V // w ∈ M} // y ∈ B} => z.1.1) ∧
    Submodule.span k
      (Set.range (fun z : {y : {w : V // w ∈ M} // y ∈ B} => z.1.1)) = ⊤

noncomputable def basesTotal.{u} (k : Type u) {V : Type u} [Field k] [AddCommGroup V]
    [Module k V] (M : Finset V) : ℕ :=
  Nat.card {B : Finset {w : V // w ∈ M} // IsBasisIn k M B}

noncomputable def basesThrough.{u} (k : Type u) {V : Type u} [Field k] [AddCommGroup V]
    [Module k V] (M : Finset V) (i : {w : V // w ∈ M}) : ℕ :=
  Nat.card {B : Finset {w : V // w ∈ M} // IsBasisIn k M B ∧ i ∈ B}

noncomputable def basesThroughPair.{u} (k : Type u) {V : Type u} [Field k]
    [AddCommGroup V] [Module k V] (M : Finset V) (i j : {w : V // w ∈ M}) : ℕ :=
  Nat.card {B : Finset {w : V // w ∈ M} // IsBasisIn k M B ∧ i ∈ B ∧ j ∈ B}

noncomputable def configurationRatio.{u} (k : Type u) {V : Type u} [Field k]
    [AddCommGroup V] [Module k V] (M : Finset V) (i j : {w : V // w ∈ M}) : ℝ :=
  ((basesTotal k M : ℝ) * (basesThroughPair k M i j : ℝ)) /
    ((basesThrough k M i : ℝ) * (basesThrough k M j : ℝ))

noncomputable def ratiosOfField.{u} (k : Type u) [Field k] : Set ℝ :=
  {r : ℝ |
    ∃ (V : Type u), ∃ (instA : AddCommGroup V),
      letI : AddCommGroup V := instA;
      ∃ (instM : Module k V),
        letI : Module k V := instM;
        ∃ (M : Finset V) (i j : {w : V // w ∈ M}),
          IsSpanningSet k M ∧ i.1 ≠ j.1 ∧ i.1 ≠ 0 ∧ j.1 ≠ 0 ∧
            r = configurationRatio k M i j}

noncomputable def correlationConstant.{u} (k : Type u) [Field k] : ℝ :=
  sSup (ratiosOfField k)

def IsUpperBoundOfRatios.{u} (k : Type u) [Field k] (C : ℝ) : Prop :=
  ∀ (V : Type u), ∀ (instA : AddCommGroup V),
    letI : AddCommGroup V := instA;
    ∀ (instM : Module k V),
      letI : Module k V := instM;
      ∀ (M : Finset V) (i j : {w : V // w ∈ M}),
        IsSpanningSet k M → i.1 ≠ j.1 → i.1 ≠ 0 → j.1 ≠ 0 →
          configurationRatio k M i j ≤ C

def claim_1 : Prop :=
  ∀ (k : Type*) [Field k],
    IsUpperBoundOfRatios k (correlationConstant k) ∧
      (∀ r : ℝ, IsUpperBoundOfRatios k r → correlationConstant k ≤ r)

end Audit.A3515s6
