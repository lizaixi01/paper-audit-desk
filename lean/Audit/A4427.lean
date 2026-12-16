import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427

open scoped BigOperators

def PrimalFeasible (m n : Nat) (a : Fin m -> Fin n -> Real) (b : Fin m -> Real) (x : Fin n -> Real) : Prop :=
  (forall i : Fin m, (∑ t : Fin n, a i t * x t) <= b i) ∧
  (forall t : Fin n, 0 <= x t ∧ x t <= 1)

def PrimalObjective (n : Nat) (pi : Fin n -> Real) (x : Fin n -> Real) : Real :=
  ∑ t : Fin n, pi t * x t

def IsPrimalOpt (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (x : Fin n -> Real) : Prop :=
  PrimalFeasible m n a b x ∧
  forall z : Fin n -> Real, PrimalFeasible m n a b z ->
    PrimalObjective n pi z <= PrimalObjective n pi x

def DualFeasible (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (p : Fin m -> Real) (y : Fin n -> Real) : Prop :=
  (forall i : Fin m, 0 <= p i) ∧
  (forall t : Fin n, 0 <= y t) ∧
  (forall t : Fin n, pi t <= (∑ i : Fin m, a i t * p i) + y t)

def DualObjective (m n : Nat) (b : Fin m -> Real) (p : Fin m -> Real) (y : Fin n -> Real) : Real :=
  (∑ i : Fin m, b i * p i) + ∑ t : Fin n, y t

def IsDualOpt (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (p : Fin m -> Real) (y : Fin n -> Real) : Prop :=
  DualFeasible m n pi a p y ∧
  forall (p' : Fin m -> Real) (y' : Fin n -> Real),
    DualFeasible m n pi a p' y' -> DualObjective m n b p y <= DualObjective m n b p' y'

def IsDualOptPrice (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (p : Fin m -> Real) : Prop :=
  ∃ y : Fin n -> Real, IsDualOpt m n pi a b p y

def PriceValue (m n : Nat) (a : Fin m -> Fin n -> Real) (p : Fin m -> Real) (t : Fin n) : Real :=
  ∑ i : Fin m, a i t * p i

noncomputable def ThresholdAlloc (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (p : Fin m -> Real) (t : Fin n) : Real :=
  if pi t > PriceValue m n a p t then (1 : Real) else 0

def ValidInput (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real) : Prop :=
  (forall t : Fin n, 0 <= pi t) ∧
  (forall (i : Fin m) (t : Fin n), 0 <= a i t ∧ a i t <= 1)

noncomputable def OptValue (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) : Real :=
  sSup {v : Real | ∃ x : Fin n -> Real, PrimalFeasible m n a b x ∧ v = PrimalObjective n pi x}

noncomputable def SampleCapacity (m n s : Nat) (eps : Real) (b : Fin m -> Real) : Fin m -> Real :=
  fun i => (1 - eps) * ((s : Real) / (n : Real)) * b i

noncomputable def DynamicCapacity (m n ell : Nat) (eps : Real) (b : Fin m -> Real) : Fin m -> Real :=
  fun i => (1 - eps * Real.sqrt ((n : Real) / (ell : Real))) * ((ell : Real) / (n : Real)) * b i

noncomputable def avgPerm (n : Nat) (F : Equiv.Perm (Fin n) -> Real) : Real := by
  classical
  exact (∑ sigma : Equiv.Perm (Fin n), F sigma) / (Nat.factorial n : Real)

noncomputable def probPerm (n : Nat) (P : Equiv.Perm (Fin n) -> Prop) : Real := by
  classical
  exact (((Finset.univ.filter (fun sigma : Equiv.Perm (Fin n) => P sigma)).card : Nat) : Real) /
    (Nat.factorial n : Real)

noncomputable def prefixPi (n ell : Nat) (pi : Fin n -> Real) (sigma : Equiv.Perm (Fin n)) :
    Fin ell -> Real :=
  fun t => if h : t.val < n then pi (sigma ⟨t.val, h⟩) else 0

noncomputable def prefixA (m n ell : Nat) (a : Fin m -> Fin n -> Real) (sigma : Equiv.Perm (Fin n)) :
    Fin m -> Fin ell -> Real :=
  fun i t => if h : t.val < n then a i (sigma ⟨t.val, h⟩) else 0

def OlaRun (m n s : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (sigma : Equiv.Perm (Fin n)) (p : Fin m -> Real) (x : Fin n -> Real) : Prop :=
  (forall t : Fin n, t.val < s -> x t = 0) ∧
  (forall t : Fin n, ¬ t.val < s ->
    x t = if ThresholdAlloc m n pi a p (sigma t) = 1 ∧
             (forall i : Fin m,
               (∑ u : Fin n, if u.val < t.val then a i (sigma u) * x u else 0) +
                 a i (sigma t) <= b i)
          then (1 : Real) else 0)

def SameInputAtMostTies (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real) : Prop :=
  forall p : Fin m -> Real,
    (Finset.univ.filter (fun t : Fin n => PriceValue m n a p t = pi t)).card <= m

noncomputable def injSamples (r R : Nat) : Finset (Fin r -> Fin R) := by
  classical
  exact Finset.univ.filter (fun f : Fin r -> Fin R => Function.Injective f)

noncomputable def probInj (r R : Nat) (P : (Fin r -> Fin R) -> Prop) : Real := by
  classical
  exact ((((injSamples r R).filter (fun f => P f)).card : Nat) : Real) /
    (((injSamples r R).card : Nat) : Real)

noncomputable def meanOf (R : Nat) (c : Fin R -> Real) : Real :=
  ((R : Real)⁻¹) * ∑ j : Fin R, c j

noncomputable def varianceOf (R : Nat) (c : Fin R -> Real) : Real :=
  ((R : Real)⁻¹) * ∑ j : Fin R, (c j - meanOf R c) ^ 2

noncomputable def spreadOf (R : Nat) (c : Fin R -> Real) : Real :=
  sSup (Set.range c) - sInf (Set.range c)

def claim_1 : Prop :=
  forall (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real) (b : Fin m -> Real)
    (xstar : Fin n -> Real) (pstar : Fin m -> Real) (ystar : Fin n -> Real),
    IsPrimalOpt m n pi a b xstar ->
    IsDualOpt m n pi a b pstar ystar ->
    (forall t : Fin n, ThresholdAlloc m n pi a pstar t <= xstar t) ∧
    (SameInputAtMostTies m n pi a ->
      (Finset.univ.filter (fun t : Fin n => xstar t ≠ ThresholdAlloc m n pi a pstar t)).card <= m)

def BudgetLower (m : Nat) (b : Fin m -> Real) (B : Real) : Prop :=
  forall i : Fin m, B <= b i

def SampleDualPrice (m n s : Nat) (eps : Real) (pi : Fin n -> Real)
    (a : Fin m -> Fin n -> Real) (b : Fin m -> Real) (sigma : Equiv.Perm (Fin n))
    (p : Fin m -> Real) : Prop :=
  IsDualOptPrice m s (prefixPi n s pi sigma) (prefixA m n s a sigma)
    (SampleCapacity m n s eps b) p

def claim_2 : Prop :=
  forall (m n s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real),
    0 < m -> 0 < n -> 0 < eps -> eps < 1 -> (hsn : s <= n) -> (hs : (s : Real) = eps * (n : Real)) ->
    ValidInput m n pi a ->
    BudgetLower m b (6 * (m : Real) * Real.log ((n : Real) / eps) / (eps ^ 3)) ->
    (1 - eps) <= probPerm n (fun sigma : Equiv.Perm (Fin n) =>
      forall p : Fin m -> Real, SampleDualPrice m n s eps pi a b sigma p ->
        forall i : Fin m,
          (∑ t : Fin n, a i t * ThresholdAlloc m n pi a p t) <= b i)

def claim_3 : Prop :=
  forall (m n s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real),
    0 < m -> 0 < n -> 0 < eps -> eps < 1 -> (hsn : s <= n) -> (hs : (s : Real) = eps * (n : Real)) ->
    ValidInput m n pi a ->
    BudgetLower m b (6 * (m : Real) * Real.log ((n : Real) / eps) / (eps ^ 3)) ->
    (1 - eps) <= probPerm n (fun sigma : Equiv.Perm (Fin n) =>
      forall p : Fin m -> Real, SampleDualPrice m n s eps pi a b sigma p ->
        (1 - 3 * eps) * OptValue m n pi a b <=
          ∑ t : Fin n, pi t * ThresholdAlloc m n pi a p t)

def claim_4 : Prop :=
  forall (m n s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real),
    0 < m -> 0 < n -> 0 < eps -> eps < 1 -> (hsn : s <= n) -> (hs : (s : Real) = eps * (n : Real)) ->
    ValidInput m n pi a -> BudgetLower m b 0 ->
    avgPerm n (fun sigma : Equiv.Perm (Fin n) =>
      OptValue m s (prefixPi n s pi sigma) (prefixA m n s a sigma)
        (SampleCapacity m n s eps b)) <= eps * OptValue m n pi a b

def claim_5 : Prop :=
  forall (m n s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real),
    0 < m -> 0 < n -> 0 < eps -> eps < 1 -> (hsn : s <= n) ->
    (hs : (s : Real) = eps * (n : Real)) -> ValidInput m n pi a ->
    BudgetLower m b (6 * (m : Real) * Real.log ((n : Real) / eps) / (eps ^ 3)) ->
    forall (ps : Equiv.Perm (Fin n) -> Fin m -> Real)
      (xs : Equiv.Perm (Fin n) -> Fin n -> Real),
      (forall sigma : Equiv.Perm (Fin n), SampleDualPrice m n s eps pi a b sigma (ps sigma)) ->
      (forall sigma : Equiv.Perm (Fin n), OlaRun m n s pi a b sigma (ps sigma) (xs sigma)) ->
      (1 - 6 * eps) * OptValue m n pi a b <=
        avgPerm n (fun sigma : Equiv.Perm (Fin n) => ∑ t : Fin n, pi (sigma t) * xs sigma t)

noncomputable def ScaledCapacity (m n k : Nat) (b : Fin m -> Real) : Fin m -> Real :=
  fun i => ((k : Real) / (n : Real)) * b i

def DynamicDualPrice (m n ell : Nat) (eps : Real) (pi : Fin n -> Real)
    (a : Fin m -> Fin n -> Real) (b : Fin m -> Real) (sigma : Equiv.Perm (Fin n))
    (p : Fin m -> Real) : Prop :=
  IsDualOptPrice m ell (prefixPi n ell pi sigma) (prefixA m n ell a sigma)
    (DynamicCapacity m n ell eps b) p

def powerTime (E s r : Nat) : Nat := (2 ^ r) * s

def claim_6 : Prop :=
  forall (m n E s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real),
    0 < m -> 0 < n -> 0 < E -> eps = ((2 : Real) ^ E)⁻¹ -> (hsn : s <= n) ->
    (hs : (s : Real) = eps * (n : Real)) -> ValidInput m n pi a ->
    BudgetLower m b (10 * (m : Real) * Real.log ((n : Real) / eps) / (eps ^ 2)) ->
    (1 - eps) <= probPerm n (fun sigma : Equiv.Perm (Fin n) =>
      forall (r : Nat), r < E -> forall p : Fin m -> Real,
        DynamicDualPrice m n (powerTime E s r) eps pi a b sigma p ->
        forall i : Fin m,
          (∑ u : Fin n, if powerTime E s r <= u.val ∧ u.val < 2 * powerTime E s r
            then a i (sigma u) * ThresholdAlloc m n pi a p (sigma u) else 0) <=
          ((powerTime E s r : Real) / (n : Real)) * b i)

def claim_7 : Prop :=
  forall (m n E s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real),
    0 < m -> 0 < n -> 0 < E -> eps = ((2 : Real) ^ E)⁻¹ -> (hsn : s <= n) ->
    (hs : (s : Real) = eps * (n : Real)) -> ValidInput m n pi a ->
    BudgetLower m b (10 * (m : Real) * Real.log ((n : Real) / eps) / (eps ^ 2)) ->
    (1 - eps) <= probPerm n (fun sigma : Equiv.Perm (Fin n) =>
      forall (r : Nat), r < E -> forall p : Fin m -> Real,
        DynamicDualPrice m n (powerTime E s r) eps pi a b sigma p ->
        let ell := powerTime E s r
        let h := eps * Real.sqrt ((n : Real) / (ell : Real))
        (1 - 2 * h - eps) * OptValue m (2 * ell) (prefixPi n (2 * ell) pi sigma)
            (prefixA m n (2 * ell) a sigma) (ScaledCapacity m n (2 * ell) b) <=
          ∑ u : Fin n, if u.val < 2 * ell
            then pi (sigma u) * ThresholdAlloc m n pi a p (sigma u) else 0)

def claim_8 : Prop :=
  forall (m n ell : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real),
    0 < m -> 0 < n -> ell <= n -> ValidInput m n pi a -> BudgetLower m b 0 ->
    avgPerm n (fun sigma : Equiv.Perm (Fin n) =>
      OptValue m ell (prefixPi n ell pi sigma) (prefixA m n ell a sigma)
        (ScaledCapacity m n ell b)) <= ((ell : Real) / (n : Real)) * OptValue m n pi a b

def ConvexFeasible (m n k : Nat) (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real)
    (x : Fin n -> Fin k -> Real) : Prop :=
  (forall i : Fin m, (∑ t : Fin n, ∑ j : Fin k, g i t j * x t j) <= b i) ∧
  (forall t : Fin n, (forall j : Fin k, 0 <= x t j) ∧
    (∑ j : Fin k, x t j) <= 1)

def ConvexObjective (n k : Nat) (f : Fin n -> Fin k -> Real) (x : Fin n -> Fin k -> Real) : Real :=
  ∑ t : Fin n, ∑ j : Fin k, f t j * x t j

def IsConvexPrimalOpt (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real)
    (x : Fin n -> Fin k -> Real) : Prop :=
  ConvexFeasible m n k g b x ∧
  forall z : Fin n -> Fin k -> Real, ConvexFeasible m n k g b z ->
    ConvexObjective n k f z <= ConvexObjective n k f x

def ConvexDualFeasible (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (p : Fin m -> Real) (q : Fin n -> Real) : Prop :=
  (forall i : Fin m, 0 <= p i) ∧ (forall t : Fin n, 0 <= q t) ∧
  (forall (t : Fin n) (j : Fin k), f t j <= q t + ∑ i : Fin m, g i t j * p i)

def ConvexDualObjective (m n : Nat) (b : Fin m -> Real) (p : Fin m -> Real) (q : Fin n -> Real) : Real :=
  (∑ i : Fin m, b i * p i) + ∑ t : Fin n, q t

def IsConvexDualOpt (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real)
    (p : Fin m -> Real) (q : Fin n -> Real) : Prop :=
  ConvexDualFeasible m n k f g p q ∧
  forall (p' : Fin m -> Real) (q' : Fin n -> Real),
    ConvexDualFeasible m n k f g p' q' ->
      ConvexDualObjective m n b p q <= ConvexDualObjective m n b p' q'

def ConvexGain (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (p : Fin m -> Real) (t : Fin n) (j : Fin k) : Real :=
  f t j - ∑ i : Fin m, g i t j * p i

def IsConvexAlloc (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (p : Fin m -> Real)
    (x : Fin n -> Fin k -> Real) : Prop :=
  forall t : Fin n,
    (forall j : Fin k, ConvexGain m n k f g p t j <= 0 ∧ x t j = 0) ∨
    (exists r : Fin k, 0 < ConvexGain m n k f g p t r ∧
      (forall j : Fin k, ConvexGain m n k f g p t j <= ConvexGain m n k f g p t r) ∧
      (forall j : Fin k, x t j = if j = r then (1 : Real) else 0))

def ConvexMaxTieAtMost (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) : Prop :=
  forall p : Fin m -> Real,
    (Finset.univ.filter (fun t : Fin n =>
      exists r s : Fin k, r ≠ s ∧ 0 < ConvexGain m n k f g p t r ∧
        ConvexGain m n k f g p t r = ConvexGain m n k f g p t s ∧
        forall j : Fin k, ConvexGain m n k f g p t j <= ConvexGain m n k f g p t r)).card <= m

def claim_9 : Prop :=
  forall (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real)
    (xstar : Fin n -> Fin k -> Real) (pstar : Fin m -> Real) (qstar : Fin n -> Real)
    (xcode : Fin n -> Fin k -> Real),
    IsConvexPrimalOpt m n k f g b xstar ->
    IsConvexDualOpt m n k f g b pstar qstar ->
    IsConvexAlloc m n k f g pstar xcode ->
    ConvexMaxTieAtMost m n k f g ->
    (Finset.univ.filter (fun t : Fin n => xstar t ≠ xcode t)).card <= m

def ValidConvexInput (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) : Prop :=
  (forall (t : Fin n) (j : Fin k), 0 <= f t j) ∧
  (forall (i : Fin m) (t : Fin n) (j : Fin k), 0 <= g i t j ∧ g i t j <= 1)

def claim_10 : Prop :=
  forall (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real),
    0 < m -> 0 < n -> 0 < k -> ValidConvexInput m n k f g ->
    forall code : (Fin m -> Real) -> Fin n -> Fin k -> Real,
      (forall p : Fin m -> Real, IsConvexAlloc m n k f g p (code p)) ->
      forall S : Finset {p : Fin m -> Real // forall i : Fin m, 0 <= p i},
        (forall p : {p : Fin m -> Real // forall i : Fin m, 0 <= p i}, p ∈ S ->
          forall q : {p : Fin m -> Real // forall i : Fin m, 0 <= p i}, q ∈ S -> p ≠ q ->
            exists t : Fin n, code p.val t ≠ code q.val t) ->
        S.card <= (n ^ m) * (k ^ (2 * m))

def claim_11 : Prop :=
  forall (R r : Nat) (c : Fin R -> Real),
    0 < r -> r <= R -> forall delta : Real, 0 < delta ->
    probInj r R (fun f : Fin r -> Fin R =>
      delta <= |(∑ i : Fin r, c (f i)) - (r : Real) * meanOf R c|) <=
      2 * Real.exp ((-(delta ^ 2)) /
        (2 * (r : Real) * varianceOf R c + delta * spreadOf R c))

def dlaTime (s r : Nat) : Nat := (2 ^ r) * s

def DlaRun (m n s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (sigma : Equiv.Perm (Fin n))
    (prices : Nat -> Fin m -> Real) (x : Fin n -> Real) : Prop :=
  (forall r : Nat, dlaTime s r < n ->
    DynamicDualPrice m n (dlaTime s r) eps pi a b sigma (prices (dlaTime s r))) ∧
  (forall t : Fin n, t.val < s -> x t = 0) ∧
  (forall t : Fin n, ¬ t.val < s ->
    exists (r : Nat), dlaTime s r <= t.val ∧ t.val < 2 * dlaTime s r ∧
      let want := ThresholdAlloc m n pi a (prices (dlaTime s r)) (sigma t)
      x t = if (forall i : Fin m,
          (∑ u : Fin n, if u.val < t.val then a i (sigma u) * x u else 0) +
            a i (sigma t) * want <= b i)
        then want else 0)

def claim_12 : Prop :=
  exists (C c : Real), 0 < C ∧ 0 < c ∧
    forall (m n s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
      (b : Fin m -> Real),
      0 < m -> 0 < n -> 0 < eps -> eps < 1 -> s <= n ->
      (s : Real) = eps * (n : Real) -> ValidInput m n pi a ->
      BudgetLower m b (c * (m : Real) * Real.log ((n : Real) / eps) / (eps ^ 2)) ->
      forall (ps : Equiv.Perm (Fin n) -> Nat -> Fin m -> Real)
        (xs : Equiv.Perm (Fin n) -> Fin n -> Real),
        (forall sigma : Equiv.Perm (Fin n), DlaRun m n s eps pi a b sigma (ps sigma) (xs sigma)) ->
        (1 - C * eps) * OptValue m n pi a b <=
          avgPerm n (fun sigma : Equiv.Perm (Fin n) => ∑ t : Fin n, pi (sigma t) * xs sigma t)

def IsOnlineAlgorithm (dec : forall (m n : Nat), (Fin m -> Fin n -> Real) ->
    (Fin n -> Real) -> (Fin m -> Real) -> Equiv.Perm (Fin n) -> Fin n -> Real) : Prop :=
  (forall (m n : Nat) (a : Fin m -> Fin n -> Real) (pi : Fin n -> Real)
    (b : Fin m -> Real) (sigma : Equiv.Perm (Fin n)) (t : Fin n),
    ValidInput m n pi a -> (forall i : Fin m, 0 <= b i) ->
    0 <= dec m n a pi b sigma t ∧ dec m n a pi b sigma t <= 1) ∧
  (forall (m n : Nat) (a : Fin m -> Fin n -> Real) (pi : Fin n -> Real)
    (b : Fin m -> Real) (sigma : Equiv.Perm (Fin n)) (t : Fin n) (i : Fin m),
    ValidInput m n pi a -> (forall i : Fin m, 0 <= b i) ->
    (∑ u : Fin n, if u.val <= t.val then a i (sigma u) * dec m n a pi b sigma u else 0) <= b i) ∧
  (forall (m n : Nat) (a : Fin m -> Fin n -> Real) (pi : Fin n -> Real)
    (b : Fin m -> Real) (sigma tau : Equiv.Perm (Fin n)) (t : Fin n),
    (forall u : Fin n, u.val <= t.val -> sigma u = tau u) ->
    forall u : Fin n, u.val <= t.val ->
      dec m n a pi b sigma u = dec m n a pi b tau u)

noncomputable def OnlineExpected (m n : Nat)
    (dec : forall (m n : Nat), (Fin m -> Fin n -> Real) ->
      (Fin n -> Real) -> (Fin m -> Real) -> Equiv.Perm (Fin n) -> Fin n -> Real)
    (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real) (b : Fin m -> Real) : Real :=
  avgPerm n (fun sigma : Equiv.Perm (Fin n) =>
    ∑ t : Fin n, pi (sigma t) * dec m n a pi b sigma t)

def claim_13 : Prop :=
  exists (c eps0 : Real), 0 < c ∧ 0 < eps0 ∧ eps0 <= 1 ∧
    forall (dec : forall (m n : Nat), (Fin m -> Fin n -> Real) ->
        (Fin n -> Real) -> (Fin m -> Real) -> Equiv.Perm (Fin n) -> Fin n -> Real),
      IsOnlineAlgorithm dec -> forall (eps : Real), 0 < eps -> eps < eps0 ->
      exists (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real) (b : Fin m -> Real),
        2 <= m ∧ 0 < n ∧ ValidInput m n pi a ∧ (forall i : Fin m, 0 < b i) ∧
        (exists i : Fin m, b i <= Real.log (m : Real) / (eps ^ 2)) ∧
        OnlineExpected m n dec pi a b <= (1 - c * eps) * OptValue m n pi a b

noncomputable def prefixF (n k ell : Nat) (f : Fin n -> Fin k -> Real)
    (sigma : Equiv.Perm (Fin n)) : Fin ell -> Fin k -> Real :=
  fun t j => if h : t.val < n then f (sigma ⟨t.val, h⟩) j else 0

noncomputable def prefixG (m n k ell : Nat) (g : Fin m -> Fin n -> Fin k -> Real)
    (sigma : Equiv.Perm (Fin n)) : Fin m -> Fin ell -> Fin k -> Real :=
  fun i t j => if h : t.val < n then g i (sigma ⟨t.val, h⟩) j else 0

noncomputable def ConvexOptValue (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real) : Real :=
  sSup {v : Real | exists x : Fin n -> Fin k -> Real,
    ConvexFeasible m n k g b x ∧ v = ConvexObjective n k f x}

def IsConvexChoice (k : Nat) (gain : Fin k -> Real) (v : Fin k -> Real) : Prop :=
  (forall j : Fin k, gain j <= 0 ∧ v j = 0) ∨
  exists r : Fin k, 0 < gain r ∧ (forall j : Fin k, gain j <= gain r) ∧
    (forall j : Fin k, v j = if j = r then (1 : Real) else 0)

def ConvexDualPrice (m n k : Nat) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real) (p : Fin m -> Real) : Prop :=
  exists q : Fin n -> Real, IsConvexDualOpt m n k f g b p q

def DlaRunConvex (m n k s : Nat) (eps : Real) (f : Fin n -> Fin k -> Real)
    (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real)
    (sigma : Equiv.Perm (Fin n)) (prices : Nat -> Fin m -> Real)
    (x : Fin n -> Fin k -> Real) : Prop :=
  (forall r : Nat, dlaTime s r < n ->
    ConvexDualPrice m (dlaTime s r) k (prefixF n k (dlaTime s r) f sigma)
      (prefixG m n k (dlaTime s r) g sigma)
      (DynamicCapacity m n (dlaTime s r) eps b) (prices (dlaTime s r))) ∧
  (forall t : Fin n, t.val < s -> forall j : Fin k, x t j = 0) ∧
  (forall t : Fin n, ¬ t.val < s ->
    exists (r : Nat), dlaTime s r <= t.val ∧ t.val < 2 * dlaTime s r ∧
      exists want : Fin k -> Real,
        IsConvexChoice k (ConvexGain m n k f g (prices (dlaTime s r)) (sigma t)) want ∧
        x t = if (forall i : Fin m,
            (∑ u : Fin n, if u.val < t.val then ∑ j : Fin k, g i (sigma u) j * x u j else 0) +
              ∑ j : Fin k, g i (sigma t) j * want j <= b i)
          then want else 0)

def claim_14 : Prop :=
  exists (C c : Real), 0 < C ∧ 0 < c ∧
    forall (m n k s : Nat) (eps : Real) (f : Fin n -> Fin k -> Real)
      (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real),
      0 < m -> 0 < n -> 0 < k -> 0 < eps -> eps < 1 -> s <= n ->
      (s : Real) = eps * (n : Real) -> ValidConvexInput m n k f g ->
      BudgetLower m b (c * (m : Real) * Real.log (((n : Real) * (k : Real)) / eps) / (eps ^ 2)) ->
      forall (ps : Equiv.Perm (Fin n) -> Nat -> Fin m -> Real)
        (xs : Equiv.Perm (Fin n) -> Fin n -> Fin k -> Real),
        (forall sigma : Equiv.Perm (Fin n), DlaRunConvex m n k s eps f g b sigma (ps sigma) (xs sigma)) ->
        (1 - C * eps) * ConvexOptValue m n k f g b <=
          avgPerm n (fun sigma : Equiv.Perm (Fin n) =>
            ∑ t : Fin n, ∑ j : Fin k, f (sigma t) j * xs sigma t j)

noncomputable def LinearRowMaxAbs (m n : Nat) (a : Fin m -> Fin n -> Real) (i : Fin m) : Real :=
  sSup (Set.range (fun t : Fin n => |a i t|))

noncomputable def ConvexRowMaxAbs (m n k : Nat) (g : Fin m -> Fin n -> Fin k -> Real)
    (i : Fin m) : Real :=
  sSup (Set.range (fun p : Fin n × Fin k => |g i p.1 p.2|))

def claim_15 : Prop :=
  (exists (C c : Real), 0 < C ∧ 0 < c ∧
    forall (m n s : Nat) (eps : Real) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
      (b : Fin m -> Real),
      0 < m -> 0 < n -> 0 < eps -> eps < 1 -> s <= n ->
      (s : Real) = eps * (n : Real) -> ValidInput m n pi a ->
      (forall (i : Fin m) (t : Fin n), a i t ≠ 1) ->
      (forall i : Fin m, LinearRowMaxAbs m n a i ≠ 0 ->
        c * (m : Real) * Real.log ((n : Real) / eps) / (eps ^ 2) <=
          b i / LinearRowMaxAbs m n a i) ->
      forall (ps : Equiv.Perm (Fin n) -> Nat -> Fin m -> Real)
        (xs : Equiv.Perm (Fin n) -> Fin n -> Real),
        (forall sigma : Equiv.Perm (Fin n), DlaRun m n s eps pi a b sigma (ps sigma) (xs sigma)) ->
        (1 - C * eps) * OptValue m n pi a b <=
          avgPerm n (fun sigma : Equiv.Perm (Fin n) => ∑ t : Fin n, pi (sigma t) * xs sigma t)) ∧
  (exists (C c : Real), 0 < C ∧ 0 < c ∧
    forall (m n k s : Nat) (eps : Real) (f : Fin n -> Fin k -> Real)
      (g : Fin m -> Fin n -> Fin k -> Real) (b : Fin m -> Real),
      0 < m -> 0 < n -> 0 < k -> 0 < eps -> eps < 1 -> s <= n ->
      (s : Real) = eps * (n : Real) -> ValidConvexInput m n k f g ->
      (forall (i : Fin m) (t : Fin n) (j : Fin k), g i t j ≠ 1) ->
      (forall i : Fin m, ConvexRowMaxAbs m n k g i ≠ 0 ->
        c * (m : Real) * Real.log (((n : Real) * (k : Real)) / eps) / (eps ^ 2) <=
          b i / ConvexRowMaxAbs m n k g i) ->
      forall (ps : Equiv.Perm (Fin n) -> Nat -> Fin m -> Real)
        (xs : Equiv.Perm (Fin n) -> Fin n -> Fin k -> Real),
        (forall sigma : Equiv.Perm (Fin n), DlaRunConvex m n k s eps f g b sigma (ps sigma) (xs sigma)) ->
        (1 - C * eps) * ConvexOptValue m n k f g b <=
          avgPerm n (fun sigma : Equiv.Perm (Fin n) =>
            ∑ t : Fin n, ∑ j : Fin k, f (sigma t) j * xs sigma t j))

noncomputable def bitSum (R : Nat) (y : Fin R -> Bool) : Real :=
  ∑ j : Fin R, if y j then (1 : Real) else 0

noncomputable def probBits (R : Nat) (P : (Fin R -> Bool) -> Prop) : Real := by
  classical
  exact ((((Finset.univ.filter (fun y : Fin R -> Bool => P y)).card : Nat) : Real) /
    ((2 : Real) ^ R))

noncomputable def extendsPrefix (R r : Nat) (hr : r <= R) (pre : Fin r -> Bool)
    (y : Fin R -> Bool) : Prop :=
  forall j : Fin r, y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ = pre j

noncomputable def condProbBits (R r : Nat) (pre : Fin r -> Bool)
    (P : (Fin R -> Bool) -> Prop) : Real := by
  classical
  exact if hr : r <= R then
    ((((Finset.univ.filter (fun y : Fin R -> Bool => extendsPrefix R r hr pre y ∧ P y)).card : Nat) : Real) /
      ((2 : Real) ^ (R - r)))
  else 0

def claim_16 : Prop :=
  exists c : Real, 0 < c ∧ c < 1 ∧
    forall (k r : Nat), 0 < k -> r <= k -> forall pre : Fin r -> Bool,
      c <= condProbBits (2 * k) r pre (fun y : Fin (2 * k) -> Bool =>
        Real.sqrt (k : Real) / 2 <= |bitSum (2 * k) y - (k : Real)|)

end Audit.A4427
