import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s56

def BoundedSeq (f : ℕ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖f n‖ ≤ M

def IsPaperUltrafilter (p : Set (Set ℕ)) : Prop :=
  (∃ S : Set ℕ, S ∈ p) ∧
  (∀ A B : Set ℕ, A ∈ p → B ∈ p → A ∩ B ∈ p) ∧
  (∀ A B : Set ℕ, A ⊆ B → A ∈ p → B ∈ p) ∧
  (∀ A : Set ℕ, A ∈ p ↔ Aᶜ ∉ p)

def principalUltrafilter (m : ℕ) : Set (Set ℕ) :=
  {S : Set ℕ | m ∈ S}

def UltraConverges (p : Set (Set ℕ)) (g : ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {n : ℕ | ‖g n - z‖ < ε} ∈ p

noncomputable def ultraLimit (p : Set (Set ℕ)) (g : ℕ → ℂ) : ℂ :=
  letI : Decidable (∃ z : ℂ, UltraConverges p g z) :=
    Classical.propDecidable (∃ z : ℂ, UltraConverges p g z)
  if h : ∃ z : ℂ, UltraConverges p g z then Classical.choose h else 0

def rightShiftNat (f : ℕ → ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n => f (n + m)

noncomputable def rightShiftUltra (f : ℕ → ℂ) (p : Set (Set ℕ)) : ℕ → ℂ :=
  fun n => ultraLimit p (fun m => f (n + m))

def shiftSet (A : Set ℕ) (m : ℕ) : Set ℕ :=
  {n : ℕ | n + m ∈ A}

def setSubUltra (A : Set ℕ) (p : Set (Set ℕ)) : Set ℕ :=
  {n : ℕ | shiftSet A n ∈ p}

noncomputable def indicatorFn (A : Set ℕ) : ℕ → ℂ :=
  fun n =>
    letI : Decidable (n ∈ A) := Classical.propDecidable (n ∈ A)
    if n ∈ A then (1 : ℂ) else 0

def claim_1 : Prop :=
  (∀ (f : ℕ → ℂ), BoundedSeq f →
    ∀ m : ℕ, rightShiftUltra f (principalUltrafilter m) = rightShiftNat f m) ∧
  (∀ (A : Set ℕ) (p : Set (Set ℕ)), IsPaperUltrafilter p →
    indicatorFn (setSubUltra A p) = rightShiftUltra (indicatorFn A) p)

end Audit.A3307s56
