import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s12

noncomputable def flipBits (n : ℕ) (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !(w i) else w i

noncomputable def sensAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f w ≠ f (flipBits n w {i}))).card

noncomputable def sens (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensAt n f)

noncomputable def bsAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.powerset.filter
    (fun B : Finset (Finset (Fin n)) =>
      (∀ b ∈ B, f w ≠ f (flipBits n w b)) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b))).sup Finset.card

noncomputable def blockSens (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (bsAt n f)

noncomputable def blockInterval (n : ℕ) (bs : ℕ) (p : Fin bs → ℕ) (i : Fin bs) : Finset (Fin n) :=
  Finset.univ.filter
    (fun j : Fin n =>
      (∑ k : Fin bs, if k.val < i.val then p k else 0) ≤ j.val ∧
      j.val < (∑ k : Fin bs, if k.val ≤ i.val then p k else 0))

def claim_1 : Prop :=
  ∀ (n bs : ℕ) (p : Fin bs → ℕ) (f : (Fin n → Bool) → Bool),
    (∀ i : Fin bs, 0 < p i) →
    (∑ i : Fin bs, p i) = n →
    blockSens n f ≥ bs →
    ∃ σ : Equiv.Perm (Fin n),
      (fun x : Fin n → Bool => f (x ∘ σ)) (fun _ => false) = false ∧
      ∀ i : Fin bs,
        (fun x : Fin n → Bool => f (x ∘ σ))
          (flipBits n (fun _ => false) (blockInterval n bs p i)) = true

end Audit.A3913s12
