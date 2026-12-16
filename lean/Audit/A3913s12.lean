import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s12

noncomputable def flipBits (n : ℕ) (w : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ S then !w i else w i

noncomputable def sensAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => f w ≠ f (flipBits n w {i}))).card

noncomputable def sens (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensAt n f)

noncomputable def blockSensAt (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  sSup {k : ℕ | ∃ B : Fin k → Finset (Fin n),
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, f w ≠ f (flipBits n w (B i))}

noncomputable def blockSens (n : ℕ) (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensAt n f)

noncomputable def prefixSum (bs : ℕ) (p : Fin bs → ℕ) (i : Fin bs) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k => k < i), p k

noncomputable def blockP (n bs : ℕ) (p : Fin bs → ℕ) (i : Fin bs) : Finset (Fin n) :=
  Finset.univ.filter (fun j => prefixSum bs p i ≤ j.val ∧ j.val < prefixSum bs p i + p i)

def claim_1 : Prop :=
  ∀ (n bs : ℕ) (f : (Fin n → Bool) → Bool) (p : Fin bs → ℕ),
    (∀ i, 0 < p i) → (∑ i, p i = n) → bs ≤ blockSens n f →
    ∃ (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)),
      let g : (Fin n → Bool) → Bool := fun x => f (flipBits n (fun i => x (σ i)) T)
      sens n g = sens n f ∧ blockSens n g = blockSens n f ∧
      g (fun _ => false) = false ∧
      ∀ i, g (flipBits n (fun _ => false) (blockP n bs p i)) = true

end Audit.A3913s12
