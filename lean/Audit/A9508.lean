import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9508

open scoped BigOperators
def IsDist (w : Bool → Bool → ℝ) : Prop :=
  (∀ a b, 0 ≤ w a b) ∧ ∑ a, ∑ b, w a b = 1
def NoSig {X Y : Type} (W : X → Y → Bool → Bool → ℝ) : Prop :=
  (∀ x y y' a, ∑ b, W x y a b = ∑ b, W x y' a b) ∧
  ∀ x x' y b, ∑ a, W x y a b = ∑ a, W x' y a b
def Succ {X Y : Type} (W : X → Y → Bool → Bool → ℝ) (f : X → Y → Bool)
    (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, if xor a b = f x y then W x y a b else 0
def TrivialCCAt {X Y : Type} (f : X → Y → Bool) (t : ℝ) : Prop :=
  ∃ W : X → Y → Bool → Bool → ℝ, ∃ guess : X → Bool → Bool → Bool,
    (∀ x y, IsDist (W x y)) ∧ NoSig W ∧
    ∀ x y, t ≤ ∑ a, ∑ m, if guess x a m = f x y then W x y a m else 0
def BoundedBiasAt {X Y : Type} (f : X → Y → Bool) (t : ℝ) : Prop :=
  ∃ W : X → Y → Bool → Bool → ℝ,
    (∀ x y, IsDist (W x y)) ∧ NoSig W ∧ ∀ x y, t ≤ Succ W f x y
-- [REPAIR] Semantic scope correction: bounded-bias threshold t is existential for each fixed function and input-length pair, matching Definition 4; it is not forced to be one constant across all functions or lengths.
def claim_2 : Prop :=
  ∀ (m n : ℕ) (f : (Fin m → Bool) → (Fin n → Bool) → Bool),
    ∀ t : ℝ, 1 / 2 < t → BoundedBiasAt f t → TrivialCCAt f t

end Audit.A9508
