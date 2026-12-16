import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s64

open Filter

def powU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : LinearIsometryEquiv (RingHom.id ℂ) H H) : ℕ → H → H
  | 0, x => x
  | n + 1, x => U (powU U n x)

def IsFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  (∀ m : ℕ, Tendsto (fun N =>
    ((((Φ N).image (fun n => n + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun n => n + m))).card : ℝ)
    / ((Φ N).card : ℝ)) atTop (nhds 0))

def HasZeroDensity (Φ : ℕ → Finset ℕ) (S : Set ℕ) : Prop :=
  Tendsto (fun N => (((Φ N : Set ℕ) ∩ S).ncard : ℝ) / ((Φ N).card : ℝ)) atTop (nhds 0)

def IsCompactElement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : LinearIsometryEquiv (RingHom.id ℂ) H H) (x : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, ∃ k : ℕ,
    1 ≤ k ∧ k ≤ K ∧ ‖powU U m x - powU U k x‖ ≤ ε

def IsWeakMixingElement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : LinearIsometryEquiv (RingHom.id ℂ) H H) (x : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ y : H, ∀ Φ : ℕ → Finset ℕ, IsFolnerSeq Φ →
    HasZeroDensity Φ {n : ℕ | ε ≤ ‖@Inner.inner ℂ H _ (powU U n x) y‖}

def claim_1 : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : LinearIsometryEquiv (RingHom.id ℂ) H H),
    (∃ W : Submodule ℂ H, (W : Set H) = {x : H | IsCompactElement U x} ∧
      IsClosed {x : H | IsCompactElement U x} ∧
      ∀ x ∈ W, U x ∈ W) ∧
    (∃ W : Submodule ℂ H, (W : Set H) = {x : H | IsWeakMixingElement U x} ∧
      IsClosed {x : H | IsWeakMixingElement U x} ∧
      ∀ x ∈ W, U x ∈ W)

end Audit.A3307s64
