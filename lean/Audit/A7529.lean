import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7529

-- Colours start at zero. Values on the diagonal are never used.
def palette {V : Type} (k : ℕ) (C : V → V → ℕ) : Prop :=
  ∀ x y : V, x ≠ y → C x y = C y x ∧ C x y < k

def closedColour {V : Type} (C : V → V → ℕ) (l c : ℕ) (w : ℕ → V) : Prop :=
  w l = w 0 ∧ ∀ i < l, w i ≠ w (i+1) ∧ C (w i) (w (i+1)) = c

-- Every odd closed walk contains an odd cycle of no greater length.
def girthAtLeast {V : Type} (C : V → V → ℕ) (r : ℕ) : Prop :=
  ∀ l c : ℕ, ∀ w : ℕ → V, Odd l → closedColour C l c w → r ≤ l

def cycleFree {V : Type} (C : V → V → ℕ) (r : ℕ) : Prop :=
  ∀ c : ℕ, ∀ w : ℕ → V, closedColour C r c w →
    Set.InjOn w (↑(Finset.range r) : Set ℕ) → False

def colourable (k n r : ℕ) : Prop :=
  ∃ C : Fin n → Fin n → ℕ, palette k C ∧ girthAtLeast C r

def claim_1 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ k : ℕ, 0 < k ∧ colourable k (2^k + 1) r

-- A cycle-free colouring on N vertices gives R at least N+1.
def claim_2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → Odd r →
    ∃ ε : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ (N : ℕ) (C : Fin N → Fin N → ℕ), palette k C ∧ cycleFree C r ∧
        ((r : ℝ) - 1) * (2 + ε)^(k-1) < (N : ℝ) + 1

def nextPart (r i j : ℕ) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = r) ∨ (j = 0 ∧ i+1 = r)

def rootedRound (n k : ℕ) (r : ℕ → ℕ) : Prop :=
  ∃ (C : Fin n → Fin n → ℕ) (o : Fin n) (part : ℕ → Fin n → ℕ),
    palette k C ∧ ∀ i < k,
      (∀ x, part i x < r i) ∧
      (∀ j < r i, ∃ x, part i x = j) ∧
      (∀ x, part i x = 0 ↔ x = o) ∧
      ∀ x y, x ≠ y → C x y = i → nextPart (r i) (part i x) (part i y)

def claim_3 : Prop :=
  ∀ (n k : ℕ) (r : ℕ → ℕ), 0 < n → 0 < k → (∀ i < k, 0 < r i) →
    rootedRound n k r →
    rootedRound (2*n-1) (k+1)
      (fun i => if i = 0 then r 0 + 2 else if i = k then 2*r 0 - 1 else r i)

def claim_4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasProd (fun i : ℕ => 1 + 1 / (2 : ℝ)^i) c ∧
    ∀ t k : ℕ, 0 < t → 0 < k →
      c * Real.sqrt 2 ^ ((t-1)*(t-2)) ≤ (k : ℝ) →
      colourable k (2^k + 1) (2^t + 1)

def productRule {V W : Type} (j : ℕ) (A : V → V → ℕ) (B : W → W → ℕ)
    (C : V × W → V × W → ℕ) : Prop :=
  ∀ x y, x ≠ y →
    (x.1 ≠ y.1 ∧ C x y = A x.1 y.1) ∨ (x.2 ≠ y.2 ∧ C x y = j + B x.2 y.2)

def blowUp {V W : Type} [DecidableEq W] (j : ℕ) (A : V → V → ℕ) (B : W → W → ℕ)
    (x y : V × W) : ℕ :=
  if x.2 = y.2 then A x.1 y.1 else j + B x.2 y.2

def claim_5 : Prop :=
  ∀ (m n j k : ℕ) (A : Fin m → Fin m → ℕ) (B : Fin n → Fin n → ℕ),
    palette j A → palette k B →
    (∀ r : ℤ, girthAtLeast A r.toNat → girthAtLeast B r.toNat →
      ∀ C : Fin m × Fin n → Fin m × Fin n → ℕ,
        palette (j+k) C → productRule j A B C → girthAtLeast C r.toNat) ∧
    (∀ r : ℕ, 3 ≤ r → Odd r → cycleFree A r → girthAtLeast B (r+1) →
      cycleFree (blowUp j A B) r)

end Audit.A7529
