import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3751s7

noncomputable def IsPolicy {S A : Type*} [Fintype A]
    (pi : S -> A → Real) : Prop :=
  (∀ s a, 0 ≤ pi s a) ∧ (∀ s, Finset.univ.sum (fun a => pi s a) = 1)

noncomputable def stepDist {S A : Type*} [Fintype S] [Fintype A] :
    Nat → (S → A → Real) → (S → S → A → Real) → (S → Real) → S → Real
  | 0, _, _, init => init
  | t + 1, pi, T, init => fun sp =>
      Finset.univ.sum (fun s => Finset.univ.sum (fun a =>
        stepDist t pi T init s * pi s a * T sp s a))

noncomputable def rewardAtStep {S A : Type*} [Fintype S] [Fintype A]
    (pi : S → A → Real) (T : S → S → A → Real) (r : S → A → Real)
    (init : S → Real) (t : Nat) : Real :=
  Finset.univ.sum (fun s => Finset.univ.sum (fun a =>
    stepDist t pi T init s * pi s a * r s a))

noncomputable def Jval {S A : Type*} [Fintype S] [Fintype A]
    (gamma : Real) (pi : S → A → Real) (T : S → S → A → Real)
    (r : S → A → Real) (init : S → Real) : Real :=
  tsum (fun t : Nat => gamma ^ t * rewardAtStep pi T r init t)

noncomputable def discMarg {S A : Type*} [Fintype S] [Fintype A]
    (gamma : Real) (pi : S → A → Real) (T : S → S → A → Real)
    (init : S → Real) (s : S) : Real :=
  tsum (fun t : Nat => (1 - gamma) * gamma ^ t * stepDist t pi T init s)

noncomputable def DCQL {S A : Type*} [Fintype A]
    (pi betahat : S → A → Real) (s : S) : Real :=
  Finset.univ.sum (fun a => pi s a * (pi s a / betahat s a - 1))

noncomputable def claim_1 : Prop :=
  ∀ {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A]
    (gamma Rmax alpha Cr_delta CT_delta : Real)
    (hgamma0 : 0 < gamma) (hgamma1 : gamma < 1) (hRmax : 0 ≤ Rmax)
    (T That : S → S → A → Real) (r rhat : S → A → Real)
    (hT : ∀ s a, 0 ≤ T s a)
    (hTsum : ∀ s a, Finset.univ.sum (fun sp => T sp s a) = 1)
    (hThat : ∀ s a, 0 ≤ That s a)
    (hThatsum : ∀ s a, Finset.univ.sum (fun sp => That sp s a) = 1)
    (hrbound : ∀ s a, |r s a| ≤ Rmax)
    (init : S → Real) (hinit : ∀ s, 0 ≤ init s)
    (hinitsum : Finset.univ.sum init = 1)
    (Dsa : S → A → Nat) (Ds : S → Nat)
    (hDs : ∀ s, Ds s = Finset.univ.sum (fun a => Dsa s a))
    (hDpos : ∀ s, 0 < Ds s)
    (betahat : S → A → Real)
    (hbetahat : ∀ s a,
      betahat s a = (Dsa s a : Real) / (Ds s : Real))
    (hconc : ∀ s a, 0 < Dsa s a →
      |rhat s a - r s a| ≤ Cr_delta / Real.sqrt (Dsa s a : Real) ∧
      (Finset.univ.sum (fun sp => |That sp s a - T sp s a|)) ≤
        CT_delta / Real.sqrt (Dsa s a : Real))
    (pistar : S → A → Real) (hpistar : IsPolicy pistar)
    (hbetahatpol : IsPolicy betahat)
    (hopt : ∀ pi : S → A → Real, IsPolicy pi →
      Jval gamma pi That rhat init -
        alpha / (1 - gamma) *
          (Finset.univ.sum (fun s =>
            discMarg gamma pi That init s * DCQL pi betahat s)) ≤
      Jval gamma pistar That rhat init -
        alpha / (1 - gamma) *
          (Finset.univ.sum (fun s =>
            discMarg gamma pistar That init s * DCQL pistar betahat s))),
    Jval gamma pistar T r init ≥
      Jval gamma betahat T r init -
        2 * (Cr_delta / (1 - gamma) +
          gamma * Rmax * CT_delta / (1 - gamma) ^ 2) *
          (Finset.univ.sum (fun s =>
            discMarg gamma pistar That init s *
              (Real.sqrt (Fintype.card A : Real) / Real.sqrt (Ds s : Real) *
                Real.sqrt (DCQL pistar betahat s + 1)))) +
        alpha / (1 - gamma) *
          (Finset.univ.sum (fun s =>
            discMarg gamma pistar That init s * DCQL pistar betahat s))

end Audit.A3751s7
