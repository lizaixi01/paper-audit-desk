import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2940s12

def flipBits (n : ℕ) (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !w i else w i

def sensAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => f w ≠ f (flipBits n w {i})).card

def sensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (fun w => sensAt n f w)

noncomputable def blockSensAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  sSup {k | ∃ blocks : Finset (Finset (Fin n)),
    blocks.card = k ∧
    (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C) ∧
    ∀ B ∈ blocks, f w ≠ f (flipBits n w B)}

noncomputable def blockSensitivity (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (fun w => blockSensAt n f w)

def allZeros (n : ℕ) : Fin n → Bool := fun _ => false

def prefixSum {bs : ℕ} (p : Fin bs → ℕ) (i : Fin bs) : ℕ :=
  (Finset.univ.filter fun j : Fin bs => j < i).sum p

def consecutiveBlock (n : ℕ) {bs : ℕ} (p : Fin bs → ℕ) (i : Fin bs) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n =>
    prefixSum p i ≤ x.val ∧ x.val < prefixSum p i + p i

def reordered (n : ℕ) (f : (Fin n → Bool) → Bool) (σ : Equiv (Fin n) (Fin n)) :
    (Fin n → Bool) → Bool :=
  fun w => f (fun i => w (σ i))

def claim_1 : Prop :=
  ∀ (n bs : ℕ) (f : (Fin n → Bool) → Bool),
    (∀ T : Finset (Fin n),
      sensitivity n (fun x => f (flipBits n x T)) = sensitivity n f ∧
      blockSensitivity n (fun x => f (flipBits n x T)) = blockSensitivity n f) ∧
    (f (allZeros n) = false →
      blockSensAt n f (allZeros n) = blockSensitivity n f →
      bs ≤ blockSensitivity n f →
      ∃ p : Fin bs → ℕ,
        (∀ i : Fin bs, 0 < p i) ∧
        (∀ i : Fin bs, prefixSum p i + p i ≤ n) ∧
        ∃ σ : Equiv (Fin n) (Fin n),
          reordered n f σ (allZeros n) = false ∧
          ∀ i : Fin bs,
            reordered n f σ (flipBits n (allZeros n) (consecutiveBlock n p i)) = true)

end Audit.A2940s12
