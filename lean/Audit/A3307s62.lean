import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s62

noncomputable def symDiffCard (Phi : Nat → Finset Nat) (N m : Nat) : Nat :=
  (((Phi N).image (fun x => x + m)) \ (Phi N) ∪ ((Phi N) \ ((Phi N).image (fun x => x + m)))).card

def FolnerSeq (Phi : Nat → Finset Nat) : Prop :=
  (forall N, (Phi N).Nonempty) ∧
  (forall m, Filter.Tendsto (fun N => ((symDiffCard Phi N m : Real) / ((Phi N).card : Real))) Filter.atTop (nhds 0))

noncomputable def BesSeminormSq (Phi : Nat → Finset Nat) (f : Nat → Complex) : Real :=
  Filter.limsup (fun N => (((Phi N).card : Real)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2)) Filter.atTop

noncomputable def BesSeminorm (Phi : Nat → Finset Nat) (f : Nat → Complex) : Real :=
  Real.sqrt (BesSeminormSq Phi f)

def InLp2 (Phi : Nat → Finset Nat) (f : Nat → Complex) : Prop :=
  exists C : Real, forall N, (((Phi N).card : Real)⁻¹ * ∑ n ∈ Phi N, ‖f n‖ ^ 2) ≤ C

noncomputable def TrigPoly (a : Nat → Complex) : Prop :=
  exists J : Nat,
    exists c : Fin J → Complex,
      exists theta : Fin J → Real,
        (forall j, 0 ≤ theta j ∧ theta j < 1) ∧
        (forall n, a n = ∑ j, c j * Complex.exp (2 * Real.pi * Complex.I * (theta j : Complex) * (n : Complex)))

def BesicovitchAlmostPeriodic (Phi : Nat → Finset Nat) (f : Nat → Complex) : Prop :=
  forall epsilon : Real, 0 < epsilon →
    exists a : Nat → Complex, TrigPoly a ∧ BesSeminorm Phi (fun n => f n - a n) < epsilon

noncomputable def BilinAverage (Phi : Nat → Finset Nat) (f h : Nat → Complex) (N : Nat) : Complex :=
  ((Phi N).card : Complex)⁻¹ * ∑ n ∈ Phi N, f n * star (h n)

noncomputable def BesicovitchPerp (Phi : Nat → Finset Nat) (f : Nat → Complex) : Prop :=
  InLp2 Phi f ∧
  (forall theta : Real, 0 ≤ theta → theta < 1 →
    Filter.Tendsto (fun N => (((Phi N).card : Complex)⁻¹ * ∑ n ∈ Phi N, f n * Complex.exp (2 * Real.pi * Complex.I * (theta : Complex) * (n : Complex)))) Filter.atTop (nhds 0))

def claim_1 : Prop :=
  forall Phi : Nat → Finset Nat,
    FolnerSeq Phi →
    forall f h : Nat → Complex,
      BesicovitchAlmostPeriodic Phi f →
      BesicovitchPerp Phi h →
      Filter.Tendsto (BilinAverage Phi f h) Filter.atTop (nhds 0)

end Audit.A3307s62
