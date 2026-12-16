import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3751s7

noncomputable def DCQL (S A : Type) [Fintype A] (pi beh : S -> A -> Real) (s : S) : Real :=
  ∑ a : A, pi s a * (pi s a / beh s a - 1)

noncomputable def ExpectState (S : Type) [Fintype S] (d : S -> Real) (f : S -> Real) : Real :=
  ∑ s : S, d s * f s

def probStep (S A : Type) [Fintype S] [Fintype A] (T : S -> A -> S -> Real)
    (pi : S -> A -> Real) (rho : S -> Real) : Nat -> S -> Real
  | 0, s => rho s
  | (n + 1), s' => ∑ s : S, ∑ a : A, probStep S A T pi rho n s * pi s a * T s a s'

noncomputable def discountedVisitation (S A : Type) [Fintype S] [Fintype A]
    (T : S -> A -> S -> Real) (pi : S -> A -> Real) (rho : S -> Real) (gamma : Real) (s : S) : Real :=
  (1 - gamma) * tsum (fun n : Nat => gamma ^ n * probStep S A T pi rho n s)

noncomputable def returnJ (S A : Type) [Fintype S] [Fintype A]
    (T : S -> A -> S -> Real) (r : S -> A -> Real) (pi : S -> A -> Real)
    (rho : S -> Real) (gamma : Real) : Real :=
  (1 / (1 - gamma)) * ∑ s : S, discountedVisitation S A T pi rho gamma s *
    ∑ a : A, pi s a * r s a

noncomputable def empiricalBehavior (S A : Type) [Fintype A]
    (countSA : S -> A -> Nat) (s : S) (a : A) : Real :=
  (countSA s a : Real) / ((∑ b : A, countSA s b : Nat) : Real)

noncomputable def cqlObjective (S A : Type) [Fintype S] [Fintype A]
    (That : S -> A -> S -> Real) (rhat : S -> A -> Real) (pi beh : S -> A -> Real)
    (rho : S -> Real) (gamma alpha : Real) : Real :=
  returnJ S A That rhat pi rho gamma -
    alpha * (1 / (1 - gamma)) *
      ExpectState S (discountedVisitation S A That pi rho gamma) (fun s => DCQL S A pi beh s)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A],
    ∀ (gamma Rmax Cr CT alpha delta : Real),
    ∀ (T That : S -> A -> S -> Real) (r rhat : S -> A -> Real) (rho : S -> Real)
    (countSA : S -> A -> Nat) (policyStar : S -> A -> Real),
      0 < gamma -> gamma < 1 ->
      delta ∈ Set.Ioo (0 : Real) 1 ->
      0 ≤ Rmax ->
      (∀ s a s', 0 ≤ T s a s') ->
      (∀ s a, ∑ s' : S, T s a s' = 1) ->
      (∀ s a s', 0 ≤ That s a s') ->
      (∀ s a, ∑ s' : S, That s a s' = 1) ->
      (∀ s, 0 ≤ rho s) ->
      (∑ s : S, rho s = 1) ->
      (∀ s a, |r s a| ≤ Rmax) ->
      (∀ s a, 0 ≤ policyStar s a) ->
      (∀ s, ∑ a : A, policyStar s a = 1) ->
      (∀ s a, 0 < countSA s a) ->
      (∀ s, 0 < ∑ b : A, countSA s b) ->
      (∀ s a, |rhat s a - r s a| ≤ Cr / Real.sqrt (countSA s a : Real)) ->
      (∀ s a, ∑ s' : S, |That s a s' - T s a s'| ≤ CT / Real.sqrt (countSA s a : Real)) ->
      (∀ pi : S -> A -> Real, (∀ s a, 0 ≤ pi s a) ->
        (∀ s, ∑ a : A, pi s a = 1) ->
        cqlObjective S A That rhat pi (empiricalBehavior S A countSA) rho gamma alpha ≤
          cqlObjective S A That rhat policyStar (empiricalBehavior S A countSA) rho gamma alpha) ->
      returnJ S A T r policyStar rho gamma ≥
        returnJ S A T r (empiricalBehavior S A countSA) rho gamma
        - 2 * (Cr / (1 - gamma) + gamma * Rmax * CT / (1 - gamma) ^ 2)
          * ExpectState S (discountedVisitation S A That policyStar rho gamma)
            (fun s => Real.sqrt (Fintype.card A : Real) / Real.sqrt (((∑ b : A, countSA s b : Nat)) : Real)
              * Real.sqrt (DCQL S A policyStar (empiricalBehavior S A countSA) s + 1))
        + alpha * (1 / (1 - gamma))
          * ExpectState S (discountedVisitation S A That policyStar rho gamma)
            (fun s => DCQL S A policyStar (empiricalBehavior S A countSA) s)

end Audit.A3751s7
