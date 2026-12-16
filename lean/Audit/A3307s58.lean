import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s58

def IsFolnerSequence (Phi : Nat → Finset Nat) : Prop :=
  (∀ N, (Phi N).Nonempty) ∧ ∀ m : Nat,
    Filter.Tendsto
      (fun N : Nat =>
        ((((Phi N).image (fun x => x + m) \ Phi N) ∪
          (Phi N \ (Phi N).image (fun x => x + m))).card : Real) /
        ((Phi N).card : Real))
      Filter.atTop
      (nhds 0)

noncomputable def besicovitchAverage
    (Phi : Nat → Finset Nat) (f : Nat → Complex) (N : Nat) : ENNReal :=
  (∑ n ∈ Phi N, ENNReal.ofReal (‖f n‖ ^ 2)) / ((Phi N).card : ENNReal)

noncomputable def besicovitchSeminorm
    (Phi : Nat → Finset Nat) (f : Nat → Complex) : ENNReal :=
  (Filter.limsup (besicovitchAverage Phi f) Filter.atTop) ^ ((1 : Real) / 2)

def EventuallyAgreesWithSubsequence
    (Psi Phi : Nat → Finset Nat) : Prop :=
  ∃ sigma : Nat → Nat,
    StrictMono sigma ∧ ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → Psi N = Phi (sigma N)

def claim_1 : Prop :=
  ∀ (Phi Psi : Nat → Finset Nat),
    IsFolnerSequence Phi →
    IsFolnerSequence Psi →
    EventuallyAgreesWithSubsequence Psi Phi →
    ∀ f : Nat → Complex,
      besicovitchSeminorm Psi f ≤ besicovitchSeminorm Phi f

end Audit.A3307s58
