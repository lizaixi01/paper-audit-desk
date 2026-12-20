import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8650

-- A joint distribution of two output bits, written with real weights.
def IsDist (w : Bool -> Bool -> ℝ) : Prop :=
  (∀ a b, 0 ≤ w a b) ∧ ∑ a, ∑ b, w a b = 1

-- No-signaling: each party marginal distribution is independent of the
-- other party input.
def NoSig {X Y : Type} (W : X -> Y -> Bool -> Bool -> ℝ) : Prop :=
  (∀ x y y' a, ∑ b, W x y a b = ∑ b, W x y' a b) ∧
  ∀ x x' y b, ∑ a, W x y a b = ∑ a, W x' y a b

-- A resource box: for every pair of inputs it returns a pair of output
-- bits with a no-signaling joint distribution.
def IsBox {U V : Type} (R : U -> V -> Bool -> Bool -> ℝ) : Prop :=
  (∀ u v, IsDist (R u v)) ∧ NoSig R

-- Success probability of a distributed computation of f, where the
-- distributed bit is the xor of the two output bits.
def Succ {X Y : Type} (W : X -> Y -> Bool -> Bool -> ℝ) (f : X -> Y -> Bool)
    (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, if xor a b = f x y then W x y a b else 0

-- A distributed protocol using boxes with input types U and V.
-- Local steps use only the local input, mix steps use shared randomness,
-- and a box step feeds local inputs to one resource box and continues
-- with each party seeing only its own box output.
inductive Protocol (U V : Type) : Type -> Type -> Type 1 where
| localStep {X Y : Type} (A : X -> Bool) (B : Y -> Bool) : Protocol U V X Y
| mixStep {X Y : Type} (Ω : Type) (s : Finset Ω) (μ : Ω -> ℝ)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω ∈ s, μ ω = 1)
    (P : Ω -> Protocol U V X Y) : Protocol U V X Y
| boxStep {X Y : Type} (u : X -> U) (v : Y -> V)
    (P : Protocol U V (X × Bool) (Y × Bool)) : Protocol U V X Y

-- The joint distribution of the two output bits of a protocol, given the
-- resource box distribution R.
def evalProtocol {U V X Y : Type} (R : U -> V -> Bool -> Bool -> ℝ) :
    Protocol U V X Y -> X -> Y -> Bool -> Bool -> ℝ
| .localStep A B, x, y, a, b =>
    (if A x = a then 1 else 0) * (if B y = b then 1 else 0)
| .mixStep _Ω s μ _ _ P, x, y, a, b => ∑ ω ∈ s, μ ω * evalProtocol R (P ω) x y a b
| .boxStep u v P, x, y, a, b =>
    ∑ a', ∑ b', R (u x) (v y) a' b' * evalProtocol R P (x, a') (y, b') a b

def Maj3 (u v w : Bool) : Bool := (u && v) || (u && w) || (v && w)

-- Nonlocal majority of three distributed bits.
def majFun (s t : Bool × Bool × Bool) : Bool :=
  Maj3 (xor s.1 t.1) (xor s.2.1 t.2.1) (xor s.2.2 t.2.2)

-- Nonlocal equality of three distributed bits.
def eqFun (s t : Bool × Bool × Bool) : Bool :=
  decide (xor s.1 t.1 = xor s.2.1 t.2.1 ∧ xor s.2.1 t.2.1 = xor s.2.2 t.2.2)

-- An approximation to a nonlocal box that is correct with probability p
-- for every pair of inputs: the xor of the outputs equals the and of
-- the inputs with probability p.
def NLB (p : ℝ) : Prop :=
  ∃ R : Bool -> Bool -> Bool -> Bool -> ℝ, IsBox R ∧
    ∀ u v, Succ R (fun u v => u && v) u v = p

-- Every Boolean function, of every input length, can be distributively
-- computed using majority boxes M with success probability at least t
-- for some fixed t above one half.
def BoundedBiasWith
    (M : (Bool × Bool × Bool) -> (Bool × Bool × Bool) -> Bool -> Bool -> ℝ) :
    Prop :=
  ∃ t : ℝ, 1 / 2 < t ∧ ∀ (n : ℕ)
    (f : (Fin n -> Bool) -> (Fin n -> Bool) -> Bool),
    ∃ P : Protocol (Bool × Bool × Bool) (Bool × Bool × Bool)
        (Fin n -> Bool) (Fin n -> Bool),
      ∀ x y, t ≤ Succ (evalProtocol M P) f x y

-- One bit of communication from Bob to Alice suffices to compute f with
-- success probability at least t: a is the local bit of Alice, m is the
-- communicated bit, and guess produces the answer of Alice.
def TrivialCCAt {X Y : Type} (f : X -> Y -> Bool) (t : ℝ) : Prop :=
  ∃ W : X -> Y -> Bool -> Bool -> ℝ, ∃ guess : X -> Bool -> Bool -> Bool,
    (∀ x y, IsDist (W x y)) ∧ NoSig W ∧
    ∀ x y, t ≤ ∑ a, ∑ m, if guess x a m = f x y then W x y a m else 0

-- Every Boolean function, of every input length, has trivial
-- probabilistic communication complexity with a uniform success bound.
def TrivialCC : Prop :=
  ∃ t : ℝ, 1 / 2 < t ∧ ∀ (n : ℕ)
    (f : (Fin n -> Bool) -> (Fin n -> Bool) -> Bool), TrivialCCAt f t

-- Lemma 1: with shared randomness, every Boolean function is biased;
-- the success probability is one half plus a term depending only on the
-- input length of Bob.
def claim_1 : Prop :=
  ∀ (U V : Type) (R : U -> V -> Bool -> Bool -> ℝ) (n : ℕ)
    (f : (Fin n -> Bool) -> (Fin n -> Bool) -> Bool),
    ∃ P : Protocol U V (Fin n -> Bool) (Fin n -> Bool),
      ∀ x y, Succ (evalProtocol R P) f x y = 1 / 2 + (1 / 2) ^ (n + 1)

-- Lemma 2: bounded bias implies trivial probabilistic communication
-- complexity, by communicating the bit of Bob.
def claim_2 : Prop :=
  ∀ M : (Bool × Bool × Bool) -> (Bool × Bool × Bool) -> Bool -> Bool -> ℝ,
    IsBox M -> BoundedBiasWith M -> TrivialCC

-- Lemma 3: if nonlocal majority can be computed with probability
-- exactly q for some q above five sixths, every Boolean function has
-- bounded bias.
def claim_3 : Prop :=
  ∀ (q : ℝ)
    (M : (Bool × Bool × Bool) -> (Bool × Bool × Bool) -> Bool -> Bool -> ℝ),
    5 / 6 < q -> IsBox M -> (∀ s t, Succ M majFun s t = q) ->
    BoundedBiasWith M

-- Lemma 4: nonlocal equality can be computed using only two perfect
-- nonlocal boxes.
def claim_4 : Prop :=
  ∀ R : Bool -> Bool -> Bool -> Bool -> ℝ, IsBox R ->
    (∀ u v, Succ R (fun u v => u && v) u v = 1) ->
    ∃ P : Protocol Bool Bool (Bool × Bool × Bool) (Bool × Bool × Bool),
      ∀ s t, Succ (evalProtocol R P) eqFun s t = 1

-- Lemma 5: nonlocal majority can be computed using only two perfect
-- nonlocal boxes.
def claim_5 : Prop :=
  ∀ R : Bool -> Bool -> Bool -> Bool -> ℝ, IsBox R ->
    (∀ u v, Succ R (fun u v => u && v) u v = 1) ->
    ∃ P : Protocol Bool Bool (Bool × Bool × Bool) (Bool × Bool × Bool),
      ∀ s t, Succ (evalProtocol R P) majFun s t = 1

-- Theorem 1: if a nonlocal box can be approximated without
-- communication with success probability above (3 + sqrt 6) / 6, every
-- Boolean function has trivial probabilistic communication complexity.
def claim_6 : Prop :=
  ∀ p : ℝ, (3 + Real.sqrt 6) / 6 < p -> NLB p -> TrivialCC

-- Corollary 1: in a world where probabilistic communication complexity
-- is nontrivial, nonlocal boxes cannot be implemented without
-- communication above the threshold probability.
def claim_7 : Prop :=
  ¬ TrivialCC -> ∀ p : ℝ, (3 + Real.sqrt 6) / 6 < p -> ¬ NLB p

end Audit.A8650
