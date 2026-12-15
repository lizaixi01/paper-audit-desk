import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3764s8

def stepDist {S : Type} [Fintype S] (P : S -> S -> Real) (init : S -> Real) : Nat -> S -> Real
  | 0 => init
  | n + 1 => fun s' => ∑ s, stepDist P init n s * P s s'

def policyKernel {S A : Type} [Fintype A] (T : S -> A -> S -> Real) (pi : S -> A -> Real) (s s' : S) : Real :=
  ∑ a, pi s a * T s a s'

def expectedRewardAt {S A : Type} [Fintype S] [Fintype A] (T : S -> A -> S -> Real) (r : S -> A -> Real) (pi : S -> A -> Real) (init : S -> Real) (n : Nat) : Real :=
  ∑ s, ∑ a, stepDist (policyKernel T pi) init n s * pi s a * r s a

noncomputable def Jval {S A : Type} [Fintype S] [Fintype A] (gamma : Real) (T : S -> A -> S -> Real) (r : S -> A -> Real) (pi : S -> A -> Real) (init : S -> Real) : Real :=
  ∑' n : Nat, gamma ^ n * expectedRewardAt T r pi init n

noncomputable def dDist {S A : Type} [Fintype S] [Fintype A] (gamma : Real) (T : S -> A -> S -> Real) (pi : S -> A -> Real) (init : S -> Real) (s : S) : Real :=
  (1 - gamma) * ∑' n : Nat, gamma ^ n * stepDist (policyKernel T pi) init n s

def countS {S A : Type} [DecidableEq S] (Dset : Finset (S × A × Real × S)) (s : S) : Real :=
  ∑ x ∈ Dset, if x.1 = s then (1 : Real) else 0

def countSA {S A : Type} [DecidableEq S] [DecidableEq A] (Dset : Finset (S × A × Real × S)) (s : S) (a : A) : Real :=
  ∑ x ∈ Dset, if x.1 = s ∧ x.2.1 = a then (1 : Real) else 0

noncomputable def hatBehavior {S A : Type} [DecidableEq S] [DecidableEq A] (Dset : Finset (S × A × Real × S)) (s : S) (a : A) : Real :=
  countSA Dset s a / countS Dset s

noncomputable def empTrans {S A : Type} [DecidableEq S] [DecidableEq A] (Dset : Finset (S × A × Real × S)) (s : S) (a : A) (s' : S) : Real :=
  (∑ x ∈ Dset, if x.1 = s ∧ x.2.1 = a ∧ x.2.2.2 = s' then (1 : Real) else 0) / countSA Dset s a

noncomputable def empReward {S A : Type} [DecidableEq S] [DecidableEq A] (Dset : Finset (S × A × Real × S)) (s : S) (a : A) : Real :=
  (∑ x ∈ Dset, if x.1 = s ∧ x.2.1 = a then x.2.2.1 else 0) / countSA Dset s a

noncomputable def DCQL {S A : Type} [Fintype A] [DecidableEq S] [DecidableEq A] (Dset : Finset (S × A × Real × S)) (pi : S -> A -> Real) (s : S) : Real :=
  ∑ a, pi s a * (pi s a / hatBehavior Dset s a - 1)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (gamma Rmax Cr Cd delta : Real)
    (T : S -> A -> S -> Real) (r : S -> A -> Real)
    (init : S -> Real) (Dataset : Finset (S × A × Real × S)) (pi : S -> A -> Real),
    0 < gamma -> gamma < 1 -> 0 < delta -> delta < 1 ->
    0 <= Rmax -> 0 <= Cr -> 0 <= Cd ->
    (∀ s a, |r s a| <= Rmax) ->
    (∀ s, 0 <= init s) -> (∑ s, init s = 1) ->
    (∀ s a s', 0 <= T s a s') -> (∀ s a, ∑ s', T s a s' = 1) ->
    (∀ s a, 0 <= pi s a) -> (∀ s, ∑ a, pi s a = 1) ->
    (∀ s, 0 < countS Dataset s) ->
    |Jval gamma (empTrans Dataset) (empReward Dataset) pi init - Jval gamma T r pi init| <=
      (Cr / (1 - gamma) + gamma * Rmax * Cd / (1 - gamma) ^ 2) *
        (∑ s, dDist gamma (empTrans Dataset) pi init s *
          (Real.sqrt (Fintype.card A : Real) / countS Dataset s *
            Real.sqrt (DCQL Dataset pi s + 1)))

end Audit.A3764s8
