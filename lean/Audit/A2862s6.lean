import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s6

structure Matroid where
  rank : ℕ

structure Fan where
  lattice : Type
  cremonaStar : ℕ → ℕ

def weightPower (F : Fan) (c : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | n + 1, a, τ => weightPower F c n (c τ * a) τ

def matroidWeight (_M : Matroid) : ℕ → ℕ := fun _ => 1

def alphaWeight (_F : Fan) : ℕ → ℕ := fun _ => 0

def degree (c : ℕ → ℕ) : ℕ := c 0

def claim_1 : Prop :=
  ∀ (M : Matroid) (F : Fan) (r k : ℕ),
    M.rank = r + 1 →
    k ≤ r →
    matroidWeight M k =
      degree
        (weightPower F (alphaWeight F) (r - k)
          (weightPower F (alphaWeight F) 0
            (weightPower F (fun τ => alphaWeight F (F.cremonaStar τ)) k
              (matroidWeight M k) 0) 0))

end Audit.A2862s6
