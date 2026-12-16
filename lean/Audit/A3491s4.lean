import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s4

def bohrSet {N : ℕ} (Γ : Set (ZMod N → ℂ)) (ρ : (ZMod N → ℂ) → ℝ) : Set (ZMod N) :=
  {n | ∀ γ ∈ Γ, ‖γ n - 1‖ < ρ γ}

noncomputable def bohrRank {N : ℕ} (Γ : Set (ZMod N → ℂ)) : ℕ :=
  Nat.card Γ

def dilateChar {N : ℕ} (c : (ZMod N)ˣ) (γ : ZMod N → ℂ) : ZMod N → ℂ :=
  fun n => γ (((c⁻¹ : (ZMod N)ˣ) : ZMod N) * n)

def dilateSet {N : ℕ} (c : (ZMod N)ˣ) (B : Set (ZMod N)) : Set (ZMod N) :=
  (fun b => (c : ZMod N) * b) '' B

def claim_1 : Prop :=
  ∀ (N : ℕ), Nat.Prime N →
  ∀ (Γ : Set (ZMod N → ℂ)) (ρ : (ZMod N → ℂ) → ℝ),
  (∀ γ ∈ Γ, 0 ≤ ρ γ ∧ ρ γ ≤ 2) →
  ∀ (c : (ZMod N)ˣ) (lam : ℝ), 0 < lam →
  ∃ (Γ' : Set (ZMod N → ℂ)) (ρ' : (ZMod N → ℂ) → ℝ),
  Γ' = dilateChar c '' Γ ∧
  (∀ γ ∈ Γ, ρ' (dilateChar c γ) = ρ γ) ∧
  (∀ γ ∈ Γ', 0 ≤ ρ' γ ∧ ρ' γ ≤ 2) ∧
  bohrRank Γ' = bohrRank Γ ∧
  bohrSet Γ' ρ' = dilateSet c (bohrSet Γ ρ) ∧
  dilateSet c (bohrSet Γ (fun γ => lam * ρ γ)) = bohrSet Γ' (fun γ => lam * ρ' γ)

end Audit.A3491s4
