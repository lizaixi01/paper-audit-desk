import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9496

open scoped BigOperators
def IsDist (w : Bool → Bool → ℝ) : Prop :=
  (∀ a b, 0 ≤ w a b) ∧ ∑ a, ∑ b, w a b = 1
def NoSig {X Y : Type} (W : X → Y → Bool → Bool → ℝ) : Prop :=
  (∀ x y y' a, ∑ b, W x y a b = ∑ b, W x y' a b) ∧
  ∀ x x' y b, ∑ a, W x y a b = ∑ a, W x' y a b
def IsBox {U V : Type} (R : U → V → Bool → Bool → ℝ) : Prop :=
  (∀ u v, IsDist (R u v)) ∧ NoSig R
def Succ {X Y : Type} (W : X → Y → Bool → Bool → ℝ) (f : X → Y → Bool)
    (x : X) (y : Y) : ℝ :=
  ∑ a, ∑ b, if xor a b = f x y then W x y a b else 0
inductive Protocol (U V : Type) : Type → Type → Type 1 where
| localStep {X Y : Type} (A : X → Bool) (B : Y → Bool) : Protocol U V X Y
| mixStep {X Y : Type} (Ω : Type) (s : Finset Ω) (μ : Ω → ℝ)
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω ∈ s, μ ω = 1)
    (P : Ω → Protocol U V X Y) : Protocol U V X Y
| boxStep {X Y : Type} (u : X → U) (v : Y → V)
    (P : Protocol U V (X × Bool) (Y × Bool)) : Protocol U V X Y
def evalProtocol {U V X Y : Type} (R : U → V → Bool → Bool → ℝ) :
    Protocol U V X Y → X → Y → Bool → Bool → ℝ
| .localStep A B, x, y, a, b =>
    (if A x = a then 1 else 0) * (if B y = b then 1 else 0)
| .mixStep _Ω s μ _ _ P, x, y, a, b => ∑ ω ∈ s, μ ω * evalProtocol R (P ω) x y a b
| .boxStep u v P, x, y, a, b =>
    ∑ a', ∑ b', R (u x) (v y) a' b' * evalProtocol R P (x, a') (y, b') a b
def Maj3 (u v w : Bool) : Bool := (u && v) || (u && w) || (v && w)
def majFun (s t : Bool × Bool × Bool) : Bool :=
  Maj3 (xor s.1 t.1) (xor s.2.1 t.2.1) (xor s.2.2 t.2.2)
def BoundedBiasWith
    (M : (Bool × Bool × Bool) → (Bool × Bool × Bool) → Bool → Bool → ℝ) : Prop :=
  ∀ (m n : ℕ) (f : (Fin m → Bool) → (Fin n → Bool) → Bool),
    ∃ t : ℝ, 1 / 2 < t ∧
      ∃ P : Protocol (Bool × Bool × Bool) (Bool × Bool × Bool) (Fin m → Bool) (Fin n → Bool),
        ∀ x y, t ≤ Succ (evalProtocol M P) f x y
def claim_3 : Prop :=
  ∀ (q : ℝ) (M : (Bool × Bool × Bool) → (Bool × Bool × Bool) → Bool → Bool → ℝ),
    5 / 6 < q → q ≤ 1 → IsBox M →
    (∀ s t, q ≤ Succ M majFun s t) → BoundedBiasWith M

end Audit.A9496
