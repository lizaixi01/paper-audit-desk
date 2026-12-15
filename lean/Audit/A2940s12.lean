import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2940s12

def flipInput {n : Nat} (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !(w i) else w i

def sensitivityAt {n : Nat} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i => f w ≠ f (flipInput w {i})).card

def hasDisjointSensitiveBlocks {n : Nat} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) (k : Nat) : Prop :=
  ∃ B : Finset (Finset (Fin n)),
    B.card = k ∧
    (∀ b ∈ B, f w ≠ f (flipInput w b)) ∧
    (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint b₁ b₂)

noncomputable def blockSensitivityAt {n : Nat} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : Nat :=
  by
    classical
    exact Nat.findGreatest (hasDisjointSensitiveBlocks f w) n

def sensitivity {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  Finset.univ.sup fun w => sensitivityAt f w

noncomputable def blockSensitivity {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  Finset.univ.sup fun w => blockSensitivityAt f w

def zeroInput (n : Nat) : Fin n → Bool :=
  fun _ => false

def shiftFunction {n : Nat} (f : (Fin n → Bool) → Bool) (T : Finset (Fin n)) : (Fin n → Bool) → Bool :=
  fun x => f (flipInput x T)

def transformedFunction {n : Nat} (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (e : Equiv.Perm (Fin n)) (c : Bool) : (Fin n → Bool) → Bool :=
  fun x => if c then !(f (flipInput (fun i => x (e i)) T)) else f (flipInput (fun i => x (e i)) T)

def blockInterval (n b : Nat) (p : Fin b → Nat) (i : Fin b) : Finset (Fin n) :=
  Finset.univ.filter fun j =>
    (∑ t : Fin b, if t < i then p t else 0) < j.val + 1 ∧
    j.val + 1 ≤ (∑ t : Fin b, if t ≤ i then p t else 0)

def claim_1 : Prop :=
  ∀ (n : Nat) (f : (Fin n → Bool) → Bool),
    (∀ T : Finset (Fin n),
      sensitivity (shiftFunction f T) = sensitivity f ∧
      blockSensitivity (shiftFunction f T) = blockSensitivity f) ∧
    (∀ b : Nat, b ≤ blockSensitivity f →
      ∃ (T : Finset (Fin n)) (e : Equiv.Perm (Fin n)) (c : Bool) (p : Fin b → Nat),
        (∀ i : Fin b, 0 < p i) ∧
        (∑ i : Fin b, p i) ≤ n ∧
        sensitivity (transformedFunction f T e c) = sensitivity f ∧
        blockSensitivity (transformedFunction f T e c) = blockSensitivity f ∧
        blockSensitivityAt (transformedFunction f T e c) (zeroInput n) =
          blockSensitivity (transformedFunction f T e c) ∧
        transformedFunction f T e c (zeroInput n) = false ∧
        ∀ i : Fin b,
          transformedFunction f T e c
            (flipInput (zeroInput n) (blockInterval n b p i)) = true)

end Audit.A2940s12
