import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2940s8

def flipBits {n : ℕ} (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !(w i) else w i

abbrev sensitive {n : ℕ} (f : (Fin n → Bool) → Bool)
    (w : Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  f w ≠ f (flipBits w S)

def inputSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => sensitive f w {i})).card

abbrev admissibleBlocks {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool)
    (B : Finset (Finset (Fin n))) : Prop :=
  (∀ C ∈ B, sensitive f w C) ∧
  (∀ C₁ ∈ B, ∀ C₂ ∈ B, C₁ ≠ C₂ → C₁ ∩ C₂ = ∅)

def inputBlockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    (fun B => admissibleBlocks f w B)).sup Finset.card

def sensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup (inputSensitivity f)

def blockSensitivity {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup (inputBlockSensitivity f)

def permissable (n s bs : ℕ) : Prop :=
  ∃ f : (Fin n → Bool) → Bool, sensitivity f = s ∧ blockSensitivity f = bs

def tableTriples : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 ≤ 12 ∧
    ((4 ≤ t.1 ∧ t.2.1 = 2 ∧ t.2.2 = 3) ∨
     (8 ≤ t.1 ∧ t.2.1 = 4 ∧ t.2.2 = 6) ∨
     (10 ≤ t.1 ∧ t.2.1 = 4 ∧ t.2.2 = 7) ∨
     (11 ≤ t.1 ∧ t.2.1 = 9 ∧ t.2.2 = 10) ∨
     (5 ≤ t.1 ∧ t.2.1 = 3 ∧ t.2.2 = 4) ∨
     (8 ≤ t.1 ∧ t.2.1 = 6 ∧ t.2.2 = 7) ∨
     (10 ≤ t.1 ∧ t.2.1 = 6 ∧ t.2.2 = 8) ∨
     (t.1 = 12 ∧ t.2.1 = 4 ∧ t.2.2 = 8) ∨
     (6 ≤ t.1 ∧ t.2.1 = 4 ∧ t.2.2 = 5) ∨
     (9 ≤ t.1 ∧ t.2.1 = 3 ∧ t.2.2 = 6) ∨
     (10 ≤ t.1 ∧ t.2.1 = 8 ∧ t.2.2 = 9) ∨
     (t.1 = 12 ∧ t.2.1 = 6 ∧ t.2.2 = 9) ∨
     (7 ≤ t.1 ∧ t.2.1 = 3 ∧ t.2.2 = 5) ∨
     (9 ≤ t.1 ∧ t.2.1 = 5 ∧ t.2.2 = 7) ∨
     (11 ≤ t.1 ∧ t.2.1 = 5 ∧ t.2.2 = 8) ∨
     (t.1 = 12 ∧ t.2.1 = 8 ∧ t.2.2 = 10) ∨
     (7 ≤ t.1 ∧ t.2.1 = 5 ∧ t.2.2 = 6) ∨
     (9 ≤ t.1 ∧ t.2.1 = 7 ∧ t.2.2 = 8) ∨
     (11 ≤ t.1 ∧ t.2.1 = 7 ∧ t.2.2 = 9) ∨
     (t.1 = 12 ∧ t.2.1 = 10 ∧ t.2.2 = 11))}

def claim_1 : Prop :=
  {t : ℕ × ℕ × ℕ | t.1 ≤ 12 ∧ permissable t.1 t.2.1 t.2.2} = tableTriples

end Audit.A2940s8
