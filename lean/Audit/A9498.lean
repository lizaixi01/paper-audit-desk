import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9498

open scoped BigOperators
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
-- [REPAIR] Semantic generalization: retain the repository's generic resource carriers and protocol interface; the witness ignores R and uses only shared randomness, so the paper's shared-randomness claim is recovered without restricting the theorem.
def claim_1 : Prop :=
  ∀ (U V : Type) (R : U → V → Bool → Bool → ℝ) (m n : ℕ)
    (f : (Fin m → Bool) → (Fin n → Bool) → Bool),
    ∃ P : Protocol U V (Fin m → Bool) (Fin n → Bool),
      ∀ x y, Succ (evalProtocol R P) f x y = 1 / 2 + (1 / 2) ^ (n + 1)

end Audit.A9498
